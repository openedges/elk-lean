import Elk.Json
/-!
# elkjs-compatible string API (`layout_api.rs`)

`layoutJson graph options` runs the full pipeline: parse → global option
defaults → import → `RecursiveGraphLayoutEngine` → materialise defaults →
transfer layout → serialise. Errors are reported like ELK Java's `Throwable.toString()`
(`<fully qualified exception class>: <message>`, `catchLayout`).
-/
namespace Elk.Api

open Elk Elk.Graph Elk.Core Elk.Core.Util Elk.Core.Data Elk.Json

/-- Registers the core metadata (algorithm plugins add their providers here). -/
def ensureInitialized : IO Unit := do
  LayoutMetaDataService.ensureInitialized

/-- Whether `msg` is already in Java's `Throwable.toString()` form: it starts with a fully
qualified exception class of the JDK, of ELK or of Gson (`java.…`/`org.eclipse.…`/`com.google.gson.…`,
last segment ending in `Exception` or `Error`), followed by `": "` or the end of the text. -/
def isJavaThrowableText (msg : String) : Bool :=
  let head := match msg.splitOn ": " with
    | h :: _ => h
    | [] => ""
  let simpleName := match (head.splitOn ".").reverse with
    | n :: _ => n
    | [] => ""
  (head.startsWith "java." || head.startsWith "org.eclipse." || head.startsWith "com.google.gson.") &&
    head.all (fun c => c.isAlphanum || c == '.' || c == '_' || c == '$') &&
    (simpleName.endsWith "Exception" || simpleName.endsWith "Error")

/-- elk-rs `catch_layout` with ELK Java's error text: an error that already names its Java
exception class (`isJavaThrowableText`, e.g. `java.lang.IllegalArgumentException: …` or
`org.eclipse.elk.graph.json.JsonImportException: …`, which is what `Throwable.toString()` gives
for the exception ELK Java throws) or mentions an `org.eclipse.elk.core.` class passes unchanged;
anything else is wrapped as `UnsupportedConfigurationException`. (elk-rs also wraps
`java.lang.*` errors, as `UnsupportedConfigurationException: java.lang.…`.) -/
def catchLayout {α : Type} (act : IO α) : IO (Except String α) := do
  try
    return .ok (← act)
  catch e =>
    let msg := toString e
    if isJavaThrowableText msg || (msg.splitOn "org.eclipse.elk.core.").length > 1 then return .error msg
    else return .error s!"{unsupportedConfigurationExceptionClass}: {msg}"

/-- The bytes that the layout transfer adds to a document, estimated from the laid-out graph `g`:
coordinates of every shape (nodes, ports, labels), the edge members and the sections with their
bend points (fitted on the synthetic benchmark inputs and a corpus sample: the compact output stays
below the input size plus this estimate, and at most about 2.3 times above it). Only the capacity of
the output buffer depends on it. -/
def transferBytesEstimate (g : ElkGraph) : Nat :=
  let bends := g.sections.foldl (fun acc s => acc + s.bendPoints.size) 0
  64 * (g.nodes.size + g.ports.size + g.labels.size) + 32 * g.edges.size + 128 * g.sections.size + 40 * bends

/-- The pipeline of `layoutValue`/`layoutJson` up to the transfer: parse the options, import, lay
out, materialise the defaults and transfer the layout. Returns the importer state and the transfer
overlay (`JsonImporter.transferLayoutOverlay`, the document unchanged), or `none` when the overlay
does not apply and `JsonImporter.transferLayout` has rewritten `st.model`; and the
`transferBytesEstimate` of the laid-out graph.

With `gson` the document is a Gson tree of ELK Java's text API (`Elk.Json.ElkGraphJson.readGraph`)
and is imported like Java's `JsonImporter` does (`GsonImportCheck.transform`: Gson's accessor
exceptions in Java's order, single-element arrays read as their element, edge section options
ignored); the written document is still `input`. -/
def layoutTransfer (input : Value) (optionsJson : String) (forceRootAlgorithm : Option String)
    (gson : Bool := false) : IO (ImporterState × Option Overlay × Nat) := do
  let defaults ← match ← GlobalOptions.parse optionsJson with
    | .ok g => pure g
    | .error e => throw (IO.userError e)
  let importDoc : ImportM NodeId := do
    if gson then GsonImportCheck.transform input else JsonImporter.transform input
  let ((root, st), g) ← (ImportM.run importDoc { defaults := some defaults }).run {}
  -- elk-rs `model_parity_layout_runner` in trace mode sets the root `ALGORITHM` to layered right
  -- after the import (`force_layered_algorithm`); `forceRootAlgorithm` reproduces that
  let g := match forceRootAlgorithm with
    | some alg => g.modifyNode root fun n => { n with props := n.props.set Elk.Core.Options.CoreOptions.ALGORITHM alg }
    | none => g
  let ((), g) ← (RecursiveGraphLayoutEngine.layout root (ProgressMonitor.null)).run g
  let materialized ← (st.defaults.getD defaults).materialize st.model
  let st := { st with model := materialized }
  let extra := transferBytesEstimate g
  -- the transfer reads the graph only
  let ((ov, st'), _) ← (ImportM.run JsonImporter.transferLayoutOverlay st).run g
  if ov.ok then return (st', some ov, extra)
  let (((), st), _) ← (ImportM.run JsonImporter.transferLayout st).run g
  return (st, none, extra)

/-- `layout_value`: lays out a parsed document. Returns the laid-out document. -/
def layoutValue (input : Value) (optionsJson : String := "") (forceRootAlgorithm : Option String := none) :
    IO (Except String Value) := do
  ensureInitialized
  catchLayout do
    match ← layoutTransfer input optionsJson forceRootAlgorithm with
    | (st, some ov, _) => return Overlay.materialize (.ofState st ov) st.model
    | (st, none, _) => return st.model

/-- Initial capacity of the output string of `layoutJson`: the input size plus the
`transferBytesEstimate` `extra` (the compact document re-renders the input and adds the layout), three
times that for pretty printing (indentation; at most about 2.6 times on the fitted inputs). An
underestimate costs one doubling of the buffer, an overestimate only untouched (virtual) memory;
the former `4 × input` (`8 ×` pretty) allocated a buffer of up to 4 GB for a 500 MB input. -/
@[inline] def outputCapacity (inputBytes extra : Nat) (pretty : Bool) : Nat :=
  let est := inputBytes + extra + 256
  if pretty then 3 * est else est

/-- Lays out the parsed document `input` of the JSON text `graphJson` (`gson`: read by ELK Java's
text API, see `layoutTransfer`) and prints the result. The compact output with document key order
is printed straight from the overlay (`OverlayPrinter.render`). -/
def layoutParsed (graphJson : String) (input : Value) (optionsJson : String) (gson pretty sortKeys : Bool)
    (forceRootAlgorithm : Option String) : IO (Except String String) := do
    ensureInitialized
    catchLayout do
      match ← layoutTransfer input optionsJson forceRootAlgorithm gson with
      | (st, some ov, extra) =>
        let cap := outputCapacity graphJson.utf8ByteSize extra pretty
        let c := Overlay.Ctx.ofState st ov
        if pretty || sortKeys then
          let v := Overlay.materialize c st.model
          return if pretty then v.renderPretty sortKeys cap else v.render sortKeys cap
        else return OverlayPrinter.render c st.model cap
      | (st, none, extra) =>
        let cap := outputCapacity graphJson.utf8ByteSize extra pretty
        return if pretty then st.model.renderPretty sortKeys cap else st.model.render sortKeys cap

/-- `layout_json`: string in, string out, with ELK Java's text API
(`ElkGraphJson.forGraph(graphJson).lenient(lenient).toElk()`, `lenient` by default like Java): the
text is read like Gson 2.15 reads it (`Elk.Json.ElkGraphJson.readGraph`: Gson's leniency, nesting
limit and error messages) and imported like `JsonImporter` (`layoutTransfer` with `gson`). Errors are
Java's `Throwable.toString()`. -/
def layoutJson (graphJson : String) (optionsJson : String := "") (lenient : Bool := true)
    (pretty : Bool := false) (sortKeys : Bool := false) (forceRootAlgorithm : Option String := none) :
    IO (Except String String) := do
  match ElkGraphJson.readGraph graphJson lenient with
  | .error e => return .error e
  | .ok input => layoutParsed graphJson input optionsJson true pretty sortKeys forceRootAlgorithm

/-- elkjs `layout(graph)` of the npm bindings (NAPI, WASM): `graphJson` is `JSON.stringify` of the
graph object, read as RFC 8259 JSON without nesting limit (`Elk.Json.parse`) and imported with
elk-lean's own importer (members of the wrong kind are ignored). -/
def layoutJsonObject (graphJson : String) (optionsJson : String := "") (pretty : Bool := false)
    (sortKeys : Bool := false) (forceRootAlgorithm : Option String := none) : IO (Except String String) := do
  match Elk.Json.parse graphJson with
  | .error e => return .error s!"Failed to parse graph JSON: {e}"
  | .ok input => layoutParsed graphJson input optionsJson false pretty sortKeys forceRootAlgorithm

private def graphFeatureName : GraphFeature → String
  | .selfLoops => "SELF_LOOPS"
  | .insideSelfLoops => "INSIDE_SELF_LOOPS"
  | .multiEdges => "MULTI_EDGES"
  | .edgeLabels => "EDGE_LABELS"
  | .ports => "PORTS"
  | .compound => "COMPOUND"
  | .clusters => "CLUSTERS"
  | .disconnected => "DISCONNECTED"

private def optionTypeName : LayoutOptionType → String
  | .undefined => "UNDEFINED"
  | .boolean => "BOOLEAN"
  | .int => "INT"
  | .string => "STRING"
  | .double => "DOUBLE"
  | .enum => "ENUM"
  | .enumSet => "ENUMSET"
  | .object => "OBJECT"

private def optionTargetName : LayoutOptionTarget → String
  | .parents => "PARENTS"
  | .nodes => "NODES"
  | .edges => "EDGES"
  | .ports => "PORTS"
  | .labels => "LABELS"

/-- Appends the `"id"`, `"name"` and `"description"` members that `JsonMetaDataConverter.createCommon`
writes: a member is left out when Java's value is `null`; the registrations never use the empty
string, so an empty string stands for `null`. -/
private def commonMembers (id name description : String) : Array (String × Value) :=
  let fields : Array (String × Value) := #[("id", .str id)]
  let fields := if name.isEmpty then fields else fields.push ("name", .str name)
  if description.isEmpty then fields else fields.push ("description", .str description)

/-- `known_layout_algorithms`: JSON array of registered algorithms, as
`JsonMetaDataConverter.toJson(LayoutAlgorithmData)` writes them for
`LayoutMetaDataService.getAlgorithmData()` (members left out when `null` or empty; the known options
in the iteration order of Java's `HashMap`). -/
def knownLayoutAlgorithmsValue : IO Value := do
  ensureInitialized
  let algs ← LayoutMetaDataService.getAlgorithmDataList
  return .arr (algs.map fun a =>
    let fields := commonMembers a.id a.name a.description
    let fields := match a.categoryId with
      | some c => fields.push ("category", .str c)
      | none => fields
    let known := a.javaKnownOptionIds
    let fields := if known.isEmpty then fields
      else fields.push ("knownOptions", .arr (known.map Value.str))
    let features := a.supportedFeatures.toArray
    let fields := if features.isEmpty then fields
      else fields.push ("supportedFeatures", .arr (features.map fun f => Value.str (graphFeatureName f)))
    .obj fields)

/-- `known_layout_options`: JSON array of registered options, as
`JsonMetaDataConverter.toJson(LayoutOptionData)` writes them for
`LayoutMetaDataService.getOptionData()`. With `choices` (elk-lean addition, `elk options --choices`;
not part of ELK Java's output) ENUM and ENUMSET options also carry their literal names
(`"choices"`). -/
def knownLayoutOptionsValue (choices : Bool := false) : IO Value := do
  ensureInitialized
  let opts ← LayoutMetaDataService.getOptionDataList
  return .arr (opts.map fun o =>
    let fields := commonMembers o.id o.name o.description
    let fields := fields.push ("group", .str o.group) |>.push ("type", .str (optionTypeName o.type))
    let targets := o.targets.toArray
    let fields := if targets.isEmpty then fields
      else fields.push ("targets", .arr (targets.map fun t => Value.str (optionTargetName t)))
    if choices && !o.choices.isEmpty then .obj (fields.push ("choices", .arr (o.choices.map Value.str)))
    else .obj fields)

/-- `known_layout_categories`, as `JsonMetaDataConverter.toJson(LayoutCategoryData)` writes them for
`LayoutMetaDataService.getCategoryData()`. -/
def knownLayoutCategoriesValue : IO Value := do
  ensureInitialized
  let cats ← LayoutMetaDataService.getCategoryDataList
  return .arr (cats.map fun c =>
    let fields := commonMembers c.id c.name c.description
    if c.layouters.isEmpty then .obj fields
    else .obj (fields.push ("knownLayouters", .arr (c.layouters.map Value.str))))

def knownLayoutAlgorithms : IO String := do return (← knownLayoutAlgorithmsValue).render
def knownLayoutOptions : IO String := do return (← knownLayoutOptionsValue).render
def knownLayoutCategories : IO String := do return (← knownLayoutCategoriesValue).render

end Elk.Api
