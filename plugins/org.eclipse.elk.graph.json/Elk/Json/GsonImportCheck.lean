import Std.Data.HashMap
import Std.Data.HashSet
import Elk.Json.Importer
import Elk.Json.Gson.JsonElement
/-!
# ELK Java's `JsonImporter` on a Gson tree: the accessor exceptions

ELK Java's text API imports the Gson tree with `JsonImporter`, whose `JsonAdapter` accessors are
Gson's: `optJSONArray`/`optJSONObject` (`getAsJsonArray`/`getAsJsonObject`: `IllegalStateException:
Not a JSON Array: …` on a member or array element of another kind, `JSON null` included),
`stringVal` (`getAsString`) and `optDouble` (`getAsDouble`, `UnsupportedOperationException:
JsonNull`, `NumberFormatException`, single-element arrays read through), and the unboxing of a
missing section or bend point coordinate (`NullPointerException`). elk-lean's importer
(`Elk.Json.JsonImporter`, shared with the elkjs object input) ignores members of the wrong kind
instead, and it applies the `layoutOptions` of edge sections, which Java never reads.

`transform` reconciles the two for the text API (`Elk.Api.layoutTransfer` with `gson`):

* `isClean`: a pure scan whether the tree has nothing of the above (no accessor exception, no
  single-element array where Java reads a scalar, no section options). This is every tree in
  practice, and the importer then sees what Java sees.
* Otherwise `check` replays `JsonImporter.transform` in Java's order (`transformNode`, then
  `transformEdges`) and throws the first exception Java throws: the accessor exceptions above, the
  importer's own exceptions that need no state (`Every element must have an id.`, `Id must be a
  string or an integer: …`, `All edge sections need a start point.`, an option value that
  `setOption` rejects). At the first exception that depends on the ids registered so far
  (`Referenced shape does not exist`, a missing source or target node, a port of another node, an
  edge without source or target, a missing edge section) it stops: elk-lean's importer throws
  that one as before. It also throws ELK Java's `IllegalArgumentException: value already present`
  for a node object equal to an earlier one (`nodeJsonMap` is a `HashBiMap`), which elk-lean's
  importer does not check. Then `normalize` gives the tree the importer reads: single-element arrays
  replaced by their element where Java reads a scalar, section options dropped. The document that
  is written back stays the original tree.
-/
namespace Elk.Json

namespace GsonImportCheck

open Elk Elk.Graph Elk.Core Elk.Json.Gson

/-! ## The scan -/

@[inline] private def strOk : Value → Bool
  | .str _ | .num _ | .bool _ => true
  | _ => false

@[inline] private def dblOk : Value → Bool
  | .num _ => true
  | .str s => (Elk.Core.Util.parseJavaDouble? s).isSome
  | _ => false

/-- An absent member, or one for which `ok` holds. -/
@[inline] private def optOk (obj : Value) (key : String) (ok : Value → Bool) : Bool :=
  match obj.get? key with
  | some v => ok v
  | none => true

/-- An options object (`layoutOptions`, `properties`, `individualSpacings`) with plain values. -/
private def optionsOk : Value → Bool
  | .obj kvs => kvs.all fun (_, v) => strOk v
  | _ => false

/-- `transformProperties`: `layoutOptions`, or `properties` without it. -/
private def propsOk (obj : Value) : Bool :=
  match obj.get? Key.layoutOptions with
  | some v => optionsOk v
  | none => optOk obj Key.properties optionsOk

/-- `transformShapeLayout`. -/
private def shapeOk (obj : Value) : Bool :=
  optOk obj Key.x dblOk && optOk obj Key.y dblOk && optOk obj Key.width dblOk && optOk obj Key.height dblOk

/-- An array member whose elements are objects with `ok`. -/
@[inline] private def arrOk (obj : Value) (key : String) (ok : Value → Bool) : Bool :=
  optOk obj key fun
    | .arr xs => xs.all fun x => x.isObj && ok x
    | _ => false

private def labelOk (l : Value) : Bool :=
  optOk l Key.text strOk && optOk l Key.id strOk && propsOk l && shapeOk l

/-- A point whose coordinates `x` and `y` are both present (`optDouble(…).doubleValue()`). -/
private def pointOk : Value → Bool
  | p@(.obj _) =>
    (match p.get? Key.x with | some v => dblOk v | none => false) &&
    (match p.get? Key.y with | some v => dblOk v | none => false)
  | _ => false

private def sectionOk (s : Value) : Bool :=
  !s.hasKey Key.layoutOptions && !s.hasKey Key.properties &&
  optOk s Key.startPoint pointOk && optOk s Key.endPoint pointOk && arrOk s Key.bendPoints pointOk &&
  optOk s "incomingShape" strOk && optOk s "outgoingShape" strOk &&
  optOk s "incomingSections" Value.isArr && optOk s "outgoingSections" Value.isArr

private def edgeOk (e : Value) : Bool :=
  propsOk e && arrOk e Key.labels labelOk &&
  (if e.hasKey Key.sources || e.hasKey Key.targets then
    optOk e Key.sources Value.isArr && optOk e Key.targets Value.isArr && arrOk e Key.sections sectionOk
  else
    optOk e "sourcePoint" pointOk && optOk e "targetPoint" pointOk && arrOk e Key.bendPoints pointOk)

private def portOk (p : Value) : Bool := propsOk p && shapeOk p && arrOk p Key.labels labelOk

/-- Whether importing node `n` (its ports, labels, children and edges) can raise none of the
exceptions of the module description and reads no single-element array. -/
partial def nodeOk (n : Value) : Bool :=
  propsOk n && optOk n Key.individualSpacings optionsOk && shapeOk n &&
  arrOk n Key.ports portOk && arrOk n Key.labels labelOk && arrOk n Key.children nodeOk &&
  arrOk n Key.edges edgeOk

/-- `nodeOk` of the root. -/
def isClean (root : Value) : Bool := nodeOk root

/-! ## The replay -/

/-- The ids registered so far: node ids (with the index of the node registered last), the parent
node of each port id (of the port registered last) and the edge section ids. -/
structure SimState where
  nodes : Std.HashMap JsonId Nat := {}
  portParent : Std.HashMap JsonId Nat := {}
  sections : Std.HashSet JsonId := {}
  nodeCount : Nat := 0
  /-- The node objects registered so far, by id (`nodeJsonMap`'s values). -/
  nodeObjs : Std.HashMap JsonId (Array Value) := {}

abbrev SimM := StateT SimState ImportM

/-- The message of the error that stops the replay (see the module description). -/
private def stopMessage : String := "elk-lean: Gson import check reached a reference check"

private def stop {α : Type} : SimM α := throw (IO.userError stopMessage)

private def jthrow {α : Type} (e : JavaError) : SimM α := throw (IO.userError e.render)

@[inline] private def ofExcept {α : Type} : Except JavaError α → SimM α
  | .ok a => pure a
  | .error e => jthrow e

/-- `optJSONArray(o, key)`. -/
private def optArray (obj : Value) (key : String) : SimM (Array Value) :=
  match obj.get? key with
  | none => pure #[]
  | some (.arr xs) => pure xs
  | some v => jthrow (notAnArray v)

/-- `optJSONObject(o, key)`. -/
private def optObject (obj : Value) (key : String) : SimM (Option Value) :=
  match obj.get? key with
  | none => pure none
  | some v@(.obj _) => pure (some v)
  | some v => jthrow (notAnObject v)

/-- `optJSONObject(arr, i)` of an element. -/
private def elemObject (v : Value) : SimM Value :=
  if v.isObj then pure v else jthrow (notAnObject v)

/-- `optString(o, key)`. -/
private def optString (obj : Value) (key : String) : SimM (Option String) :=
  match obj.get? key with
  | none => pure none
  | some v => some <$> ofExcept (getAsString v)

/-- `optDouble(o, key)`. -/
private def optDouble (obj : Value) (key : String) : SimM (Option Float) :=
  match obj.get? key with
  | none => pure none
  | some v => some <$> ofExcept (getAsDouble v)

/-- The text of the `NullPointerException` of `section.startX = it` with a `null` `it`. -/
private def npeIt : JavaError :=
  { cls := Elk.Core.nullPointerExceptionClass,
    message := "Cannot invoke \"java.lang.Double.doubleValue()\" because \"it\" is null" }

/-- The text of the `NullPointerException` of `createBendPoint(section, optDouble(…), …)` with a
`null` coordinate. -/
private def npeBend : JavaError :=
  { cls := Elk.Core.nullPointerExceptionClass,
    message := "Cannot invoke \"java.lang.Double.doubleValue()\" because the return value of " ++
      "\"org.eclipse.elk.graph.json.JsonAdapter.optDouble(com.google.gson.JsonObject, String)\" is null" }

/-- `getId(o)`. -/
private def getId (obj : Value) : SimM JsonId :=
  match obj.get? Key.id with
  | some v => JsonAdapter.asId v
  | none => throwJsonImport "Every element must have an id."

/-- The options loop of `transformProperties`/`transformIndividualSpacings` (`setOption` may
reject a value). -/
private def options (opts : Value) : SimM Unit := do
  if let .obj kvs := opts then
    for (k, v) in kvs do
      let s ← ofExcept (getAsString v)
      let _ ← (JsonImporter.setOption {} k s : ImportM PropertyMap)

/-- `transformProperties`. -/
private def properties (obj : Value) : SimM Unit := do
  match ← optObject obj Key.layoutOptions with
  | some o => options o
  | none => if let some o ← optObject obj Key.properties then options o

/-- `transformShapeLayout`. -/
private def shapeLayout (obj : Value) : SimM Unit := do
  let _ ← optDouble obj Key.x
  let _ ← optDouble obj Key.y
  let _ ← optDouble obj Key.width
  let _ ← optDouble obj Key.height

/-- `transformLabels`. -/
private def labels (obj : Value) : SimM Unit := do
  for l in ← optArray obj Key.labels do
    let l ← elemObject l
    let _ ← optString l Key.text
    if l.hasKey Key.id then let _ ← optString l Key.id
    properties l
    shapeLayout l

/-- `transformPort`. -/
private def port (p : Value) (parent : Nat) : SimM Unit := do
  let id ← getId p
  modify fun s => { s with portParent := s.portParent.insert id parent }
  let _ ← optString p Key.id
  properties p
  shapeLayout p
  labels p

/-- `transformNode` (and `transformChildNodes`). -/
private partial def node (n : Value) : SimM Unit := do
  let id ← getId n
  let idx := (← get).nodeCount
  -- `nodeJsonMap.put(node, obj)` (a `HashBiMap`): an equal object with the same hash registered before
  let earlier := (← get).nodeObjs.getD id #[]
  let h := Gson.hashCode n
  if earlier.any fun o => Gson.hashCode o == h && Gson.equals o n then
    throwIllegalArgument s!"value already present: {toJsonString n}"
  modify fun s => { s with nodes := s.nodes.insert id idx, nodeCount := idx + 1,
                           nodeObjs := s.nodeObjs.insert id (earlier.push n) }
  let _ ← optString n Key.id
  properties n
  if let some sp ← optObject n Key.individualSpacings then options sp
  shapeLayout n
  for p in ← optArray n Key.ports do port (← elemObject p) idx
  labels n
  for c in ← optArray n Key.children do node (← elemObject c)

/-- A point of `fillEdgeSectionCoordinates`/`transformPrimitiveEdgeLayout` (`x` and `y` assigned
in turn; `required`: a missing point is the importer's error `msg`). -/
private def point (obj : Value) (key : String) (required : Option String) : SimM Unit := do
  match ← optObject obj key with
  | some p =>
    if (← optDouble p Key.x).isNone then jthrow npeIt
    if (← optDouble p Key.y).isNone then jthrow npeIt
  | none => if let some msg := required then throwJsonImport msg

/-- The bend points loop (`createBendPoint(section, optDouble(x), optDouble(y))`). -/
private def bendPoints (obj : Value) : SimM Unit := do
  for b in ← optArray obj Key.bendPoints do
    let b ← elemObject b
    if (← optDouble b Key.x).isNone then jthrow npeBend
    if (← optDouble b Key.y).isNone then jthrow npeBend

/-- `shapeById(id)`: stops when no node or port has the id. -/
private def shapeById (id : JsonId) : SimM Unit := do
  let s ← get
  if !(s.nodes.contains id || s.portParent.contains id) then stop

/-- `transformEdgeSections`. -/
private def edgeSections (e : Value) : SimM Unit := do
  let mut refs : Array JsonId := #[]
  for sec in ← optArray e Key.sections do
    let sec ← elemObject sec
    let id ← getId sec
    modify fun s => { s with sections := s.sections.insert id }
    let _ ← optString sec Key.id
    point sec Key.startPoint (some "All edge sections need a start point.")
    point sec Key.endPoint (some "All edge sections need an end point.")
    bendPoints sec
    if let some sh ← optString sec "incomingShape" then shapeById (.str sh)
    if let some sh ← optString sec "outgoingShape" then shapeById (.str sh)
    for r in ← optArray sec "incomingSections" do refs := refs.push (← JsonAdapter.asId r)
    for r in ← optArray sec "outgoingSections" do refs := refs.push (← JsonAdapter.asId r)
  let s ← get
  if refs.any (!s.sections.contains ·) then stop

/-- `transformEdge`. -/
private def edge (e : Value) : SimM Unit := do
  let _ ← getId e
  let _ ← optString e Key.id
  let sources ← optArray e Key.sources
  for x in sources do shapeById (← JsonAdapter.asId x)
  let targets ← optArray e Key.targets
  for x in targets do shapeById (← JsonAdapter.asId x)
  if sources.isEmpty || targets.isEmpty then stop
  properties e
  edgeSections e
  labels e

/-- The node and port of one end of `transformPrimitiveEdge`. -/
private def primitiveEnd (e : Value) (nodeKey portKey : String) : SimM Unit := do
  let n ← JsonAdapter.asId ((e.get? nodeKey).getD .null)
  let p ← match e.get? portKey with
    | some v => some <$> JsonAdapter.asId v
    | none => pure none
  let s ← get
  let some nodeIdx := s.nodes[n]? | stop
  if let some p := p then
    if let some parent := s.portParent[p]? then
      if parent != nodeIdx then stop

/-- `transformPrimitiveEdge` (with `transformPrimitiveEdgeLayout`). -/
private def primitiveEdge (e : Value) : SimM Unit := do
  let _ ← getId e
  let _ ← optString e Key.id
  primitiveEnd e "source" "sourcePort"
  primitiveEnd e "target" "targetPort"
  properties e
  if e.hasKey "sourcePoint" || e.hasKey "targetPoint" || e.hasKey Key.bendPoints then
    point e "sourcePoint" none
    point e "targetPoint" none
    bendPoints e
  labels e

/-- `transformEdges`. -/
private partial def edges (n : Value) : SimM Unit := do
  for e in ← optArray n Key.edges do
    let e ← elemObject e
    if e.hasKey Key.sources || e.hasKey Key.targets then edge e else primitiveEdge e
  for c in ← optArray n Key.children do edges (← elemObject c)

/-- Replays `JsonImporter.transform(root)` (see the module description). -/
def check (root : Value) : ImportM Unit := do
  let run : SimM Unit := do
    node root
    edges root
  try
    let _ ← run.run {}
  catch e =>
    if toString e != stopMessage then throw e

/-! ## The tree the importer reads -/

@[inline] private def mapMember (kvs : Array (String × Value)) (key : String) (f : Value → Value) :
    Array (String × Value) :=
  kvs.map fun (k, v) => if k == key then (k, f v) else (k, v)

@[inline] private def mapElems (f : Value → Value) : Value → Value
  | .arr xs => .arr (xs.map f)
  | v => v

@[inline] private def mapOptions : Value → Value
  | .obj kvs => .obj (kvs.map fun (k, v) => (k, unwrapSingle v))
  | v => v

private def normCommon (kvs : Array (String × Value)) : Array (String × Value) :=
  kvs.map fun (k, v) =>
    if k == Key.layoutOptions || k == Key.properties || k == Key.individualSpacings then (k, mapOptions v)
    else if k == Key.x || k == Key.y || k == Key.width || k == Key.height then (k, unwrapSingle v)
    else (k, v)

private def normPoint : Value → Value
  | .obj kvs => .obj (mapMember (mapMember kvs Key.x unwrapSingle) Key.y unwrapSingle)
  | v => v

private def normLabel : Value → Value
  | .obj kvs => .obj (mapMember (mapMember (normCommon kvs) Key.text unwrapSingle) Key.id unwrapSingle)
  | v => v

private def normSection : Value → Value
  | .obj kvs =>
    let kvs := kvs.filter fun (k, _) => k != Key.layoutOptions && k != Key.properties
    let kvs := mapMember (mapMember kvs Key.startPoint normPoint) Key.endPoint normPoint
    let kvs := mapMember kvs Key.bendPoints (mapElems normPoint)
    .obj (mapMember (mapMember kvs "incomingShape" unwrapSingle) "outgoingShape" unwrapSingle)
  | v => v

private def normEdge : Value → Value
  | .obj kvs =>
    let kvs := mapMember (normCommon kvs) Key.labels (mapElems normLabel)
    let kvs := mapMember (mapMember kvs "sourcePoint" normPoint) "targetPoint" normPoint
    .obj (mapMember (mapMember kvs Key.bendPoints (mapElems normPoint)) Key.sections (mapElems normSection))
  | v => v

private def normPort : Value → Value
  | .obj kvs => .obj (mapMember (normCommon kvs) Key.labels (mapElems normLabel))
  | v => v

/-- The tree the importer reads for `root` (see the module description). -/
partial def normalize : Value → Value
  | .obj kvs =>
    let kvs := mapMember (normCommon kvs) Key.labels (mapElems normLabel)
    let kvs := mapMember (mapMember kvs Key.ports (mapElems normPort)) Key.children (mapElems normalize)
    .obj (mapMember kvs Key.edges (mapElems normEdge))
  | v => v

/-- `JsonImporter.transform(root)` of ELK Java's text API (see the module description): an unclean
tree is checked first and the normalised tree imported (the importer's document is then `root`
again). For a clean tree the importer runs directly; when it fails, or when two nodes have the same
id (two equal node objects are Java's `IllegalArgumentException: value already present: …` of
`nodeJsonMap`), `check` decides which exception comes first in Java's order. -/
def transform (root : Value) : ImportM NodeId := do
  if !isClean root then
    check root
    let n ← JsonImporter.transform (normalize root)
    ImportM.modI fun s => { s with model := root }
    return n
  try
    let n ← JsonImporter.transform root
    if (← ImportM.getI).nodeIdMap.size != (← ImportM.getG).nodes.size then check root
    return n
  catch e =>
    check root
    throw e

end GsonImportCheck

end Elk.Json
