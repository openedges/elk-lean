import Elk.Json.ImporterState
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# JSON import (`org.eclipse.elk.graph.json.JsonImporter`, part 2: `transform`)

Builds the `ElkGraph` arena from an ELK JSON document, remembering for every
element the JSON path it came from and its JSON id, so `transferLayout` can
write the results back into the same document.
-/

namespace Elk.Json

open Elk Elk.Graph Elk.Core Elk.Core.Util Elk.Core.Math Elk.Core.Options Elk.Core.Data
open ImportM

namespace JsonImporter

/-- Looks up option metadata by key (full id, legacy id or unique suffix), cached per import. -/
def optionDataFor (id : String) : ImportM (Option LayoutOptionData) := do
  match (← getI).optionCache.get? id with
  | some d => return d
  | none =>
    let d ← LayoutMetaDataService.getOptionDataBySuffix id
    modI fun s => { s with optionCache := s.optionCache.insert id d }
    return d

/-- Index of the `enumMemo` entry for option `oid` and value `value` from `i` (`memo.size` if none). -/
private def enumMemoIndex (memo : Array (String × String × PropValue)) (oid value : String) (i : Nat) : Nat :=
  if h : i < memo.size then
    let e := memo[i]
    if e.1 == oid && e.2.1 == value then i else enumMemoIndex memo oid value (i + 1)
  else memo.size
termination_by memo.size - i

/-- Entries kept in `enumMemo` (ENUM/ENUMSET values repeat across the elements of a graph, e.g.
`port.side`; a short list compares faster than a hash map). -/
private def ENUM_MEMO_SIZE : Nat := 16

/-- `LayoutOptionData.parseValue`, memoised per import for ENUM/ENUMSET options (pure parsers: a
memo hit returns the value a new parse would). -/
def parseOptionValue (od : LayoutOptionData) (value : String) : ImportM (Option PropValue) := do
  match od.type with
  | .enum | .enumSet =>
    -- an empty or `null` value is decided by `parseValue` itself (no parser call)
    if value.isEmpty || value == "null" then return od.parseValue value
    let memo := (← getI).enumMemo
    let i := enumMemoIndex memo od.id value 0
    if h : i < memo.size then return some memo[i].2.2
    match od.parseValue value with
    | some v =>
      if memo.size < ENUM_MEMO_SIZE then modI (·.pushEnumMemo (od.id, value, v))
      return some v
    | none => return none
  | .object => LayoutMetaDataService.parseValueIO od value
  | _ => return od.parseValue value

/-- The options ELK Java 0.12.0 registers with type `OBJECT` and a class that is no `IDataObject`
(Java ids, from `LayoutMetaDataService.getOptionData()` of the reference JVM): their string values
cannot be parsed (`LayoutOptionData.createDataInstance` throws). Options that elk-lean registers as
objects without parser but that ELK Java does not know (`mrtree.graphProperties`) stay ignored, like
Java's unknown options. -/
def javaObjectOptionsWithoutDataType : Array String := #[
  "org.eclipse.elk.disco.debug.discoGraph", "org.eclipse.elk.disco.debug.discoPolys",
  "org.eclipse.elk.labelManager", "org.eclipse.elk.labels.labelManager",
  "org.eclipse.elk.layered.considerModelOrder.groupModelOrder.cmEnforcedGroupOrders",
  "org.eclipse.elk.layered.wrapping.cutting.cuts", "org.eclipse.elk.layered.wrapping.validify.forbiddenIndices",
  "org.eclipse.elk.resolvedAlgorithm", "org.eclipse.elk.topdown.sizeApproximator"]

/-- `set_option`: parses the string value with the option's parser and stores
it under the canonical id. Unknown options and unparsable values are ignored.

An option of type `OBJECT` whose class is no `IDataObject` (no parser here: `labelManager`,
`wrapping.cutting.cuts`, `wrapping.validify.forbiddenIndices`, `cmEnforcedGroupOrders`,
`topdown.sizeApproximator`, `resolvedAlgorithm`, the DisCo debug options) cannot be parsed from a
string: Java `LayoutOptionData.parseValue` → `createDataInstance` throws
`IllegalStateException("IDataType class expected for layout option " + id)` for every value other
than `null` and the empty string, which `JsonImporter.setOption` does not catch. -/
def setOption (props : PropertyMap) (id : String) (value : String) : ImportM PropertyMap := do
  match ← optionDataFor id with
  | some od =>
    if od.type == .object && od.parser.isNone && !value.isEmpty && value != "null" then
      -- the Java id (elk-lean keeps the layered options under `org.eclipse.elk.alg.layered.*` with
      -- the Java id `org.eclipse.elk.layered.*` as legacy id)
      let javaId := match od.legacyIds.find? (·.startsWith "org.eclipse.elk.layered.") with
        | some l => l
        | none => od.id
      if javaObjectOptionsWithoutDataType.contains javaId then
        throwIllegalState s!"IDataType class expected for layout option {javaId}"
    match ← parseOptionValue od value with
    | some v => return props.setRawById od.id v
    | none => return props
  | none => return props

/-- Applies `setOption` to every entry of an options entry array. -/
private def applyOptionEntries (kvs : Array (String × Value)) (props : PropertyMap) : ImportM PropertyMap := do
  let mut props := props
  for (k, v) in kvs do
    props ← setOption props k (← JsonAdapter.stringVal v)
  return props

/-- `transform_authored_properties`: `layoutOptions` (or `properties`) of the element. -/
def transformAuthoredProperties (obj : Value) (m : UInt64) (props : PropertyMap) : ImportM PropertyMap := do
  let options := match JsonAdapter.optObjectK obj m Key.bLayoutOptions Key.layoutOptions with
    | some o => some o
    | none => JsonAdapter.optObjectK obj m Key.bProperties Key.properties
  if let some (.obj kvs) := options then
    applyOptionEntries kvs props
  else
    return props

/-- `transform_properties`: authored options merged with the per-call defaults (`m`: member mask of
`obj`, `Value.keyMaskOf`). -/
def transformProperties (obj : Value) (m : UInt64) (props : PropertyMap) : ImportM PropertyMap := do
  match (← getI).defaults with
  | some g =>
    -- without defaults the effective options are the authored ones (and the cache is unchanged)
    if g.values.isEmpty then return ← transformAuthoredProperties obj m props
    let (opts, g') ← g.effectiveOptions obj
    modI (·.setDefaults g')
    applyOptionEntries opts props
  | none => transformAuthoredProperties obj m props

/-- Applies per-call defaults (when non-empty) or pre-scanned `layoutOptions`/`properties` entries. -/
@[inline] private def applyPropsFast (obj : Value) (hasDefaults : Bool)
    (loObj propsObj : Option (Array (String × Value))) (props : PropertyMap) : ImportM PropertyMap := do
  if hasDefaults then
    match (← getI).defaults with
    | some g =>
      let (opts, g') ← g.effectiveOptions obj
      modI (·.setDefaults g')
      applyOptionEntries opts props
    | none =>
      match loObj with
      | some kvs => applyOptionEntries kvs props
      | none => match propsObj with | some kvs => applyOptionEntries kvs props | none => pure props
  else
    match loObj with
    | some kvs => applyOptionEntries kvs props
    | none => match propsObj with | some kvs => applyOptionEntries kvs props | none => pure props

/-- Whether `transformProperties obj` can change the properties: per-call defaults, or an options
object (`layoutOptions` or `properties`) on the element. -/
def hasProperties (obj : Value) (m : UInt64) : ImportM Bool := do
  match (← getI).defaults with
  | some g => if !g.values.isEmpty then return true
  | none => pure ()
  return (JsonAdapter.optObjectK obj m Key.bLayoutOptions Key.layoutOptions).isSome ||
    (JsonAdapter.optObjectK obj m Key.bProperties Key.properties).isSome

/-- `transform_individual_spacings`: the `individualSpacings` object. -/
def transformIndividualSpacings (obj : Value) (m : UInt64) (props : PropertyMap) : ImportM PropertyMap := do
  match JsonAdapter.optObjectK obj m Key.bIndividualSpacings Key.individualSpacings with
  | some (.obj kvs) =>
    let individual : IndividualSpacings := (props.get CoreOptions.SPACING_INDIVIDUAL).getD {}
    let inner ← applyOptionEntries kvs individual.props
    return props.set CoreOptions.SPACING_INDIVIDUAL { individual with props := inner }
  | _ => return props

/-- `transformIndividualSpacings` on an already-scanned `individualSpacings` entry array. -/
private def applyIndividualSpacingsEntries (kvs : Array (String × Value)) (props : PropertyMap) :
    ImportM PropertyMap := do
  let individual : IndividualSpacings := (props.get CoreOptions.SPACING_INDIVIDUAL).getD {}
  let inner ← applyOptionEntries kvs individual.props
  return props.set CoreOptions.SPACING_INDIVIDUAL { individual with props := inner }

/-- `x`, `y`, `width`, `height` of a shape after `read_shape_layout` and `double_value_valid`, and
whether every present member was a valid number. -/
structure ShapeRead where
  x : Float
  y : Float
  w : Float
  h : Float
  ok : Bool

/-- `double_value_valid` of a present value: non-finite coordinates become `0`. -/
@[inline] private def validCoord (v : Float) : Float := if v.isFinite then v else fl0p0

/-- `optDouble` + `double_value_valid` of a single JSON value. -/
@[inline] private def parseShapeCoord (v : Value) (cur : Float) : Float × Bool :=
  match v with
  | .num n => (validCoord n.toFloat, true)
  | .str s =>
    match parseJavaDouble? s with  -- Gson `getAsDouble` of a string: `Double.parseDouble`
    | some f => (validCoord f, true)
    | none => (cur, false)
  | .null => (cur, true)
  | _ => (cur, false)

/-- `optDouble` + `double_value_valid` of the member `key` (first occurrence), pure: `cur` when
absent or `null`, `false` in the second component for an invalid value. -/
@[inline] private def shapeField (kvs : Array (String × Value)) (m b : UInt64) (key : String) (cur : Float) :
    Float × Bool :=
  let i := if m &&& b == 0 then kvs.size else Value.keyIndex kvs key
  if h : i < kvs.size then parseShapeCoord kvs[i].2 cur else (cur, true)

/-- `readShapeLayout` and the coordinate update (absent members keep `cx`, …) as one pure function
(no `Option`/tuple results, the update closure gets plain floats). -/
def readShape (obj : Value) (m : UInt64) (cx cy cw ch : Float) : ShapeRead :=
  match obj with
  | .obj kvs =>
    let (x, okx) := shapeField kvs m Key.bX Key.x cx
    let (y, oky) := shapeField kvs m Key.bY Key.y cy
    let (w, okw) := shapeField kvs m Key.bWidth Key.width cw
    let (h, okh) := shapeField kvs m Key.bHeight Key.height ch
    ⟨x, y, w, h, okx && oky && okw && okh⟩
  | _ => ⟨cx, cy, cw, ch, true⟩

/-- `register_node`; returns the JSON id. -/
def registerNode (n : NodeId) (obj : Value) (m : UInt64) (path : JPath) : ImportM JsonId := do
  let id ← JsonAdapter.getIdK obj m
  modI (·.addNode id n path)
  return id

/-- `register_port`; returns the JSON id. -/
def registerPort (p : PortId) (obj : Value) (m : UInt64) (path : JPath) : ImportM JsonId := do
  let id ← JsonAdapter.getIdK obj m
  modI (·.addPort id p path)
  return id

/-- `register_edge`; returns the JSON id. -/
def registerEdge (e : EdgeId) (obj : Value) (m : UInt64) (path : JPath) : ImportM JsonId := do
  let id ← JsonAdapter.getIdK obj m
  let containing := ((← getG).edge e).containingNode
  modI (·.addEdge id e path containing)
  return id

/-- `register_section`; returns the JSON id. -/
def registerSection (sec : SectionId) (obj : Value) (m : UInt64) (path : JPath) : ImportM JsonId := do
  let id ← JsonAdapter.getIdK obj m
  modI (·.addSection id sec path)
  return id

/-- `idSave obj` after `getId obj` returned `id`: a string id is the member itself (`stringVal` of a
string), a numeric one is rendered again (`stringVal`'s number form). -/
@[inline] def idSaveOf (obj : Value) (id : JsonId) : ImportM (Option String) :=
  match id with
  | .str s => pure (some s)
  | .int _ => JsonAdapter.idSave obj

/-- Java `throw formatError(msg + " (edge id: '" + jsonObj.idSave + "').")` of
`JsonImporter.transformEdge`/`transformPrimitiveEdge`/`transformEdgeSections`: the edge's `id` member
as Gson's `getAsString` gives it (`idSave`; `id` is the edge's registered id). -/
@[noinline] def throwEdgeImport {α : Type} (msg : String) (obj : Value) (id : JsonId) : ImportM α := do
  let ident ← idSaveOf obj id
  throwJsonImport s!"{msg} (edge id: '{ident.getD "null"}')."

/-- `idSave` from the already-looked-up `id` member value (no rescan). -/
@[inline] private def idSaveFromVal (v : Value) (id : JsonId) : ImportM (Option String) :=
  match id with
  | .str s => pure (some s)
  | .int _ => return some (← JsonAdapter.stringVal v)

/-- `shape_by_id`: node or port with the given id. -/
def shapeById (id : JsonId) : ImportM ConnectableId := do
  let st ← getI
  match st.nodeIdMap.get? id with
  | some n => return .node n
  | none =>
    match st.portIdMap.get? id with
    | some p => return .port p
    | none => throwJsonImport s!"Referenced shape does not exist: {id.asString}"

/-! ## Single-pass element field scanners (`USize` + `Array.uget`, register-threaded accumulators) -/

/-- Fields extracted in one pass over a label JSON object. -/
private structure LabelFields where
  idVal : Option Value := none
  textVal : Option Value := none
  loObj : Option (Array (String × Value)) := none
  propsObj : Option (Array (String × Value)) := none
  x : Float := fl0p0
  y : Float := fl0p0
  w : Float := fl0p0
  h : Float := fl0p0
  shapeOk : Bool := true
  deriving Inhabited

private partial def scanLabelFieldsRec (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) (seen : UInt32) (idVal textVal : Option Value)
    (loObj propsObj : Option (Array (String × Value))) (x y w ht : Float) (shapeOk : Bool) : LabelFields :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    if j < 29 then
      let bit : UInt32 := (1 : UInt32) <<< j.toUInt32
      if seen &&& bit != 0 then
        scanLabelFieldsRec kvs sz hsz (i + 1) seen idVal textVal loObj propsObj x y w ht shapeOk
      else
        let seen' := seen ||| bit
        match j.toUInt32 with
        | 0 => scanLabelFieldsRec kvs sz hsz (i + 1) seen' (some kv.2) textVal loObj propsObj x y w ht shapeOk
        | 1 => let (x', ok) := parseShapeCoord kv.2 x; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj propsObj x' y w ht (shapeOk && ok)
        | 2 => let (y', ok) := parseShapeCoord kv.2 y; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj propsObj x y' w ht (shapeOk && ok)
        | 3 => let (w', ok) := parseShapeCoord kv.2 w; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj propsObj x y w' ht (shapeOk && ok)
        | 4 => let (h', ok) := parseShapeCoord kv.2 ht; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj propsObj x y w h' (shapeOk && ok)
        | 6 => scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal (some kv.2) loObj propsObj x y w ht shapeOk
        | 8 => let lo' := match kv.2 with | .obj o => some o | _ => loObj; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal lo' propsObj x y w ht shapeOk
        | 9 => let po' := match kv.2 with | .obj o => some o | _ => propsObj; scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj po' x y w ht shapeOk
        | _ => scanLabelFieldsRec kvs sz hsz (i + 1) seen' idVal textVal loObj propsObj x y w ht shapeOk
    else scanLabelFieldsRec kvs sz hsz (i + 1) seen idVal textVal loObj propsObj x y w ht shapeOk
  else ⟨idVal, textVal, loObj, propsObj, x, y, w, ht, shapeOk⟩

/-- Fields extracted in one pass over a port JSON object. -/
private structure PortFields where
  idVal : Option Value := none
  loObj : Option (Array (String × Value)) := none
  propsObj : Option (Array (String × Value)) := none
  labelsArr : Option (Array Value) := none
  x : Float := fl0p0
  y : Float := fl0p0
  w : Float := fl0p0
  h : Float := fl0p0
  shapeOk : Bool := true
  deriving Inhabited

private partial def scanPortFieldsRec (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) (seen : UInt32) (idVal : Option Value)
    (loObj propsObj : Option (Array (String × Value))) (labelsArr : Option (Array Value))
    (x y w ht : Float) (shapeOk : Bool) : PortFields :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    if j < 29 then
      let bit : UInt32 := (1 : UInt32) <<< j.toUInt32
      if seen &&& bit != 0 then
        scanPortFieldsRec kvs sz hsz (i + 1) seen idVal loObj propsObj labelsArr x y w ht shapeOk
      else
        let seen' := seen ||| bit
        match j.toUInt32 with
        | 0 => scanPortFieldsRec kvs sz hsz (i + 1) seen' (some kv.2) loObj propsObj labelsArr x y w ht shapeOk
        | 1 => let (x', ok) := parseShapeCoord kv.2 x; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj labelsArr x' y w ht (shapeOk && ok)
        | 2 => let (y', ok) := parseShapeCoord kv.2 y; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj labelsArr x y' w ht (shapeOk && ok)
        | 3 => let (w', ok) := parseShapeCoord kv.2 w; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj labelsArr x y w' ht (shapeOk && ok)
        | 4 => let (h', ok) := parseShapeCoord kv.2 ht; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj labelsArr x y w h' (shapeOk && ok)
        | 5 => let la' := match kv.2 with | .arr xs => some xs | _ => labelsArr; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj la' x y w ht shapeOk
        | 8 => let lo' := match kv.2 with | .obj o => some o | _ => loObj; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal lo' propsObj labelsArr x y w ht shapeOk
        | 9 => let po' := match kv.2 with | .obj o => some o | _ => propsObj; scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj po' labelsArr x y w ht shapeOk
        | _ => scanPortFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj labelsArr x y w ht shapeOk
    else scanPortFieldsRec kvs sz hsz (i + 1) seen idVal loObj propsObj labelsArr x y w ht shapeOk
  else ⟨idVal, loObj, propsObj, labelsArr, x, y, w, ht, shapeOk⟩

/-- Fields extracted in one pass over a node JSON object. -/
private structure NodeFields where
  idVal : Option Value := none
  loObj : Option (Array (String × Value)) := none
  propsObj : Option (Array (String × Value)) := none
  indivObj : Option (Array (String × Value)) := none
  portsArr : Option (Array Value) := none
  labelsArr : Option (Array Value) := none
  childrenArr : Option (Array Value) := none
  edgesCount : Nat := 0
  x : Float := fl0p0
  y : Float := fl0p0
  w : Float := fl0p0
  h : Float := fl0p0
  shapeOk : Bool := true
  deriving Inhabited

private partial def scanNodeFieldsRec (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) (seen : UInt32) (idVal : Option Value)
    (loObj propsObj indivObj : Option (Array (String × Value)))
    (portsArr labelsArr childrenArr : Option (Array Value))
    (edgesCount : Nat) (x y w ht : Float) (shapeOk : Bool) : NodeFields :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    if j < 29 then
      let bit : UInt32 := (1 : UInt32) <<< j.toUInt32
      if seen &&& bit != 0 then
        scanNodeFieldsRec kvs sz hsz (i + 1) seen idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
      else
        let seen' := seen ||| bit
        match j.toUInt32 with
        | 0 => scanNodeFieldsRec kvs sz hsz (i + 1) seen' (some kv.2) loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
        | 1 => let (x', ok) := parseShapeCoord kv.2 x; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x' y w ht (shapeOk && ok)
        | 2 => let (y', ok) := parseShapeCoord kv.2 y; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y' w ht (shapeOk && ok)
        | 3 => let (w', ok) := parseShapeCoord kv.2 w; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w' ht (shapeOk && ok)
        | 4 => let (h', ok) := parseShapeCoord kv.2 ht; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w h' (shapeOk && ok)
        | 5 => let la' := match kv.2 with | .arr xs => some xs | _ => labelsArr; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr la' childrenArr edgesCount x y w ht shapeOk
        | 7 => let pa' := match kv.2 with | .arr xs => some xs | _ => portsArr; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj pa' labelsArr childrenArr edgesCount x y w ht shapeOk
        | 8 => let lo' := match kv.2 with | .obj o => some o | _ => loObj; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal lo' propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
        | 9 => let po' := match kv.2 with | .obj o => some o | _ => propsObj; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj po' indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
        | 10 => let ca' := match kv.2 with | .arr xs => some xs | _ => childrenArr; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr ca' edgesCount x y w ht shapeOk
        | 11 => let ec' := match kv.2 with | .arr xs => xs.size | _ => edgesCount; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr ec' x y w ht shapeOk
        | 28 => let io' := match kv.2 with | .obj o => some o | _ => indivObj; scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj io' portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
        | _ => scanNodeFieldsRec kvs sz hsz (i + 1) seen' idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
    else scanNodeFieldsRec kvs sz hsz (i + 1) seen idVal loObj propsObj indivObj portsArr labelsArr childrenArr edgesCount x y w ht shapeOk
  else ⟨idVal, loObj, propsObj, indivObj, portsArr, labelsArr, childrenArr, edgesCount, x, y, w, ht, shapeOk⟩

/-- Fields extracted in one pass over an edge JSON object to detect the simple-edge fast path. -/
private structure EdgeFields where
  idVal : Option Value := none
  sourcesArr : Option (Array Value) := none
  targetsArr : Option (Array Value) := none
  hasSourcesOrTargets : Bool := false
  hasExtra : Bool := false
  deriving Inhabited

private partial def scanEdgeFieldsRec (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) (seen : UInt32) (idVal : Option Value) (sourcesArr targetsArr : Option (Array Value))
    (hasSourcesOrTargets hasExtra : Bool) : EdgeFields :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    if j < 29 then
      let bit : UInt32 := (1 : UInt32) <<< j.toUInt32
      if seen &&& bit != 0 then
        scanEdgeFieldsRec kvs sz hsz (i + 1) seen idVal sourcesArr targetsArr hasSourcesOrTargets hasExtra
      else
        let seen' := seen ||| bit
        match j.toUInt32 with
        | 0 => scanEdgeFieldsRec kvs sz hsz (i + 1) seen' (some kv.2) sourcesArr targetsArr hasSourcesOrTargets hasExtra
        | 5 | 8 | 9 | 18 => scanEdgeFieldsRec kvs sz hsz (i + 1) seen' idVal sourcesArr targetsArr hasSourcesOrTargets true
        | 12 =>
          let sa' := match kv.2 with | .arr xs => some xs | _ => sourcesArr
          scanEdgeFieldsRec kvs sz hsz (i + 1) seen' idVal sa' targetsArr true hasExtra
        | 13 =>
          let ta' := match kv.2 with | .arr xs => some xs | _ => targetsArr
          scanEdgeFieldsRec kvs sz hsz (i + 1) seen' idVal sourcesArr ta' true hasExtra
        | _ => scanEdgeFieldsRec kvs sz hsz (i + 1) seen' idVal sourcesArr targetsArr hasSourcesOrTargets hasExtra
    else scanEdgeFieldsRec kvs sz hsz (i + 1) seen idVal sourcesArr targetsArr hasSourcesOrTargets hasExtra
  else ⟨idVal, sourcesArr, targetsArr, hasSourcesOrTargets, hasExtra⟩

/-- Finds the first `edges` and `children` array members of a node object in one pass (length-filtered
before string equality). -/
private partial def findEdgesAndChildrenLoop (kvs : Array (String × Value)) (sz : USize)
    (hsz : sz = kvs.usize) (i : USize) (seenEdges seenChildren : Bool)
    (edges? children? : Option (Array Value)) : Option (Array Value) × Option (Array Value) :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let k := kv.1
    let len := Utf8.usize k
    if len == 5 && !seenEdges && k == Key.edges then
      let e? := match kv.2 with | .arr xs => some xs | _ => none
      if seenChildren then (e?, children?)
      else findEdgesAndChildrenLoop kvs sz hsz (i + 1) true false e? children?
    else if len == 8 && !seenChildren && k == Key.children then
      let c? := match kv.2 with | .arr xs => some xs | _ => none
      if seenEdges then (edges?, c?)
      else findEdgesAndChildrenLoop kvs sz hsz (i + 1) false true edges? c?
    else findEdgesAndChildrenLoop kvs sz hsz (i + 1) seenEdges seenChildren edges? children?
  else (edges?, children?)

/-! ## Single-shot arena builders (RC=1 in-place updates) -/

@[noinline] private def pushNodeChildAt (nodes : Array ElkNode) (pIdx : Nat) (child : NodeId) : Array ElkNode :=
  nodes.modifyIn pIdx fun nd => { nd with children := nd.children.push child }

@[noinline] private def pushNodePortAt (nodes : Array ElkNode) (pIdx : Nat) (port : PortId) : Array ElkNode :=
  nodes.modifyIn pIdx fun nd => { nd with ports := nd.ports.push port }

@[noinline] private def pushNodeContainedEdgeAt (nodes : Array ElkNode) (pIdx : Nat) (e : EdgeId) : Array ElkNode :=
  nodes.modifyIn pIdx fun nd => { nd with containedEdges := nd.containedEdges.push e }

@[noinline] private def pushNodeOutgoingAt (nodes : Array ElkNode) (nIdx : Nat) (e : EdgeId) : Array ElkNode :=
  nodes.modifyIn nIdx fun nd => { nd with outgoingEdges := nd.outgoingEdges.push e }

@[noinline] private def pushNodeIncomingAt (nodes : Array ElkNode) (nIdx : Nat) (e : EdgeId) : Array ElkNode :=
  nodes.modifyIn nIdx fun nd => { nd with incomingEdges := nd.incomingEdges.push e }

@[noinline] private def pushPortOutgoingAt (ports : Array ElkPort) (pIdx : Nat) (e : EdgeId) : Array ElkPort :=
  ports.modifyIn pIdx fun pt => { pt with outgoingEdges := pt.outgoingEdges.push e }

@[noinline] private def pushPortIncomingAt (ports : Array ElkPort) (pIdx : Nat) (e : EdgeId) : Array ElkPort :=
  ports.modifyIn pIdx fun pt => { pt with incomingEdges := pt.incomingEdges.push e }

/-- Creates a fully initialised `ElkNode`, pushes it into `g.nodes`, and links it to `parent.children`
(zero return tuple: caller already knows `id = ⟨g.nodes.size⟩`, `firstPort = g.ports.size`, etc.). -/
@[noinline] private def createNodeInPlace (g : ElkGraph) (parent : Option NodeId) (ident : Option String)
    (x y w h : Float) (props : PropertyMap) (childCap portCap edgeCap : Nat) : ElkGraph :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    let id : NodeId := ⟨nodes.size⟩
    let nd : ElkNode :=
      { identifier := ident, x, y, width := w, height := h, props, parent,
        children := if childCap == 0 then #[] else Array.emptyWithCapacity childCap,
        ports := if portCap == 0 then #[] else Array.emptyWithCapacity portCap,
        containedEdges := if edgeCap == 0 then #[] else Array.emptyWithCapacity edgeCap }
    let nodes := nodes.push nd
    let nodes := match parent with
      | some p => pushNodeChildAt nodes p.idx id
      | none => nodes
    ⟨nodes, ports, edges, labels, sections⟩

/-- Creates a fully initialised `ElkPort`, links it to `parent.ports`, and returns `(g', p, labels.size)`. -/
@[noinline] private def createPortDirect (g : ElkGraph) (parent : NodeId) (ident : Option String)
    (x y w h : Float) (props : PropertyMap) : ElkGraph × PortId × Nat :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    let id : PortId := ⟨ports.size⟩
    let firstLabel := labels.size
    let pt : ElkPort := { identifier := ident, x, y, width := w, height := h, props, parent := some parent }
    let ports := ports.push pt
    let nodes := pushNodePortAt nodes parent.idx id
    (⟨nodes, ports, edges, labels, sections⟩, id, firstLabel)

/-- Creates a fully initialised `ElkLabel` and links it to `parent.labels`. -/
@[noinline] private def createLabelDirect (g : ElkGraph) (parent : ElementId) (text : String)
    (ident : Option String) (x y w h : Float) (props : PropertyMap) : ElkGraph × LabelId :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    let id : LabelId := ⟨labels.size⟩
    let lb : ElkLabel := { identifier := ident, x, y, width := w, height := h, props, parent := some parent, text }
    let labels := labels.push lb
    match parent with
    | .node n =>
      let nodes := nodes.modifyIn n.idx fun x => { x with labels := x.labels.push id }
      (⟨nodes, ports, edges, labels, sections⟩, id)
    | .port p =>
      let ports := ports.modifyIn p.idx fun x => { x with labels := x.labels.push id }
      (⟨nodes, ports, edges, labels, sections⟩, id)
    | .edge e =>
      let edges := edges.modifyIn e.idx fun x => { x with labels := x.labels.push id }
      (⟨nodes, ports, edges, labels, sections⟩, id)
    | .label pl =>
      let labels := labels.modifyIn pl.idx fun x => { x with labels := x.labels.push id }
      (⟨nodes, ports, edges, labels, sections⟩, id)

/-- Appends a brand-new 1-source 1-target edge and connects its endpoints and container in place
(zero return tuple; without `.contains` scans: the new edge id cannot appear in any adjacency array yet). -/
@[noinline] private def pushSimpleEdgeInPlace (g : ElkGraph) (ident : Option String)
    (container : Option NodeId) (src tgt : ConnectableId) : ElkGraph :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    let id : EdgeId := ⟨edges.size⟩
    let ed : ElkEdge := { identifier := ident, containingNode := container, sources := #[src], targets := #[tgt] }
    let edges := edges.push ed
    let nodes := match container with
      | some c => pushNodeContainedEdgeAt nodes c.idx id
      | none => nodes
    let (nodes, ports) := match src with
      | .node n => (pushNodeOutgoingAt nodes n.idx id, ports)
      | .port p => (nodes, pushPortOutgoingAt ports p.idx id)
    let (nodes, ports) := match tgt with
      | .node n => (pushNodeIncomingAt nodes n.idx id, ports)
      | .port p => (nodes, pushPortIncomingAt ports p.idx id)
    ⟨nodes, ports, edges, labels, sections⟩

/-- Creates a 1-source 1-target edge with exact `ElkGraphUtil.updateContainment` semantics in one
graph update (fast path handles same-parent and parent-child containment directly). Reads the new
edge id from `g'` *after* `pushSimpleEdgeInPlace` so `g.edges` is never kept live across the push. -/
private def createSimpleEdgeInPlace (g : ElkGraph) (parent : NodeId) (ident : Option String)
    (src tgt : ConnectableId) : ElkGraph :=
  let srcNode := match src with | .node n => some n | .port p => (g.port p).parent
  let tgtNode := match tgt with | .node n => some n | .port p => (g.port p).parent
  let (needFull, container) : Bool × Option NodeId :=
    match srcNode, tgtNode with
    | some sn, some tn =>
      let sp := (g.node sn).parent
      let tp := (g.node tn).parent
      if sp == tp then (false, sp)
      else if tp == some sn then (false, some sn)
      else if sp == some tn then (false, some tn)
      else (true, some parent)
    | _, _ => (false, none)
  let g := pushSimpleEdgeInPlace g ident container src tgt
  if needFull then ElkGraphUtil.updateContainment g ⟨g.edges.size - 1⟩ else g

/-- Pre-allocates empty `ElkGraph` arenas up front when importing into a fresh graph. -/
@[noinline] private def preallocGraph (g : ElkGraph) (nodes ports edges labels : Nat) : ElkGraph :=
  if g.nodes.isEmpty && g.ports.isEmpty && g.edges.isEmpty && g.labels.isEmpty then
    { nodes := Array.emptyWithCapacity nodes
      ports := Array.emptyWithCapacity ports
      edges := Array.emptyWithCapacity edges
      labels := Array.emptyWithCapacity labels
      sections := g.sections }
  else g

/-! ## Labels, ports, nodes and edges -/

/-- Imports an already-extracted `labels` array onto `parent`. -/
private def transformLabelsArr (labels : Array Value) (parent : ElementId) (path : JPath)
    (hasDefaults : Bool) : ImportM Unit := do
  for h : i in [0:labels.size] do
    let labelObj := labels[i]
    match labelObj with
    | .obj kvs =>
      let labelPath := JPath.child path Key.labels i
      let lf := scanLabelFieldsRec kvs kvs.usize rfl 0 0 none none none none fl0p0 fl0p0 fl0p0 fl0p0 true
      let text ← match lf.textVal with
        | some v => JsonAdapter.stringVal v
        | none => pure ""
      let ident ← match lf.idVal with
        | some v => pure (some (← JsonAdapter.stringVal v))
        | none => pure none
      let props ← applyPropsFast labelObj hasDefaults lf.loObj lf.propsObj {}
      if !lf.shapeOk then throwJsonImport "Invalid number value."
      let l ← modifyGetThe ElkGraph fun g =>
        let (g, l) := createLabelDirect g parent text ident lf.x lf.y lf.w lf.h props
        (l, g)
      modI (·.addLabelPath l labelPath)
    | _ => pure ()

/-- `transform_labels`. -/
def transformLabels (obj : Value) (m : UInt64) (parent : ElementId) (path : JPath) : ImportM Unit := do
  let some labels := JsonAdapter.optArrayK obj m Key.bLabels Key.labels | return
  let hasDefaults := match (← getI).defaults with | some g => !g.values.isEmpty | none => false
  transformLabelsArr labels parent path hasDefaults

/-- `transform_port` with pre-checked `hasDefaults`. -/
private def transformPortFast (obj : Value) (parent : NodeId) (path : JPath) (hasDefaults : Bool) : ImportM Unit := do
  match obj with
  | .obj kvs =>
    let pf := scanPortFieldsRec kvs kvs.usize rfl 0 0 none none none none fl0p0 fl0p0 fl0p0 fl0p0 true
    let some idV := pf.idVal | throwJsonImport "Every element must have an id."
    let id ← JsonAdapter.asId idV
    let ident ← idSaveFromVal idV id
    let props ← applyPropsFast obj hasDefaults pf.loObj pf.propsObj {}
    if !pf.shapeOk then throwJsonImport "Invalid number value."
    let (p, firstLabel) ← modifyGetThe ElkGraph fun g =>
      let (g, p, fl) := createPortDirect g parent ident pf.x pf.y pf.w pf.h props
      ((p, fl), g)
    modI (·.addPortFull id p path firstLabel)
    if let some labels := pf.labelsArr then
      transformLabelsArr labels (.port p) path hasDefaults
  | _ => throwJsonImport "Every element must have an id."

/-- `transform_port`. -/
def transformPort (obj : Value) (parent : NodeId) (path : JPath) : ImportM Unit := do
  let hasDefaults := match (← getI).defaults with | some g => !g.values.isEmpty | none => false
  transformPortFast obj parent path hasDefaults

/-- `transform_ports`. -/
def transformPorts (obj : Value) (m : UInt64) (parent : NodeId) (path : JPath) : ImportM Unit := do
  let some ports := JsonAdapter.optArrayK obj m Key.bPorts Key.ports | return
  let hasDefaults := match (← getI).defaults with | some g => !g.values.isEmpty | none => false
  for h : i in [0:ports.size] do
    let portObj := ports[i]
    if !portObj.isObj then continue
    transformPortFast portObj parent (.child path Key.ports i) hasDefaults

/-- Tight tail-recursive batch loop over consecutive plain leaf children (`!hasDefaults`, no ports,
labels, children, or options) directly on exclusive `(g, st)` with zero `IO.Ref` swaps or
`Range`/tuple allocations per node. Stops and returns the index of the first child needing the full
`transformNodeFast` path (or `sz` when done). -/
private partial def importLeafChildrenBatch (children : Array Value) (sz : USize) (hsz : sz = children.usize)
    (i : USize) (parent : NodeId) (parentPath : JPath) (g : ElkGraph) (st : ImporterState) :
    ElkGraph × ImporterState × USize :=
  if h : i < sz then
    match children.uget i (Value.lt_size_of_lt_usize_arr children i (hsz ▸ h)) with
    | .obj kvs =>
      let nf := scanNodeFieldsRec kvs kvs.usize rfl 0 0 none none none none none none none 0 fl0p0 fl0p0 fl0p0 fl0p0 true
      if nf.shapeOk && nf.portsArr.isNone && nf.labelsArr.isNone && nf.childrenArr.isNone &&
         nf.loObj.isNone && nf.propsObj.isNone && nf.indivObj.isNone then
        match nf.idVal with
        | some (.str s) =>
          let g := createNodeInPlace g (some parent) (some s) nf.x nf.y nf.w nf.h {} 0 0 nf.edgesCount
          let se := g.nodes.size
          let n : NodeId := ⟨se - 1⟩
          let fp := g.ports.size
          let fl := g.labels.size
          let st := st.addLeafNode (.str s) n (.child parentPath Key.children i.toNat) fp fl se
          importLeafChildrenBatch children sz hsz (i + 1) parent parentPath g st
        | _ => (g, st, i)
      else (g, st, i)
    | _ => importLeafChildrenBatch children sz hsz (i + 1) parent parentPath g st
  else (g, st, i)

/-- `transform_node` with pre-checked `hasDefaults` (single-pass member scan, batched leaf children). -/
private partial def transformNodeFast (obj : Value) (path : JPath) (parent : Option NodeId)
    (hasDefaults : Bool) : ImportM NodeId := do
  match obj with
  | .obj kvs =>
    let nf := scanNodeFieldsRec kvs kvs.usize rfl 0 0 none none none none none none none 0 fl0p0 fl0p0 fl0p0 fl0p0 true
    let some idV := nf.idVal | throwJsonImport "Every element must have an id."
    let id ← JsonAdapter.asId idV
    let ident ← idSaveFromVal idV id
    let props ← applyPropsFast obj hasDefaults nf.loObj nf.propsObj {}
    let props ← match nf.indivObj with
      | some ikvs => applyIndividualSpacingsEntries ikvs props
      | none => pure props
    if !nf.shapeOk then throwJsonImport "Invalid number value."
    let isLeaf := nf.portsArr.isNone && nf.labelsArr.isNone && nf.childrenArr.isNone
    if isLeaf then
      let (n, firstPort, firstLabel, subtreeEnd) ← modifyGetThe ElkGraph fun g =>
        let g := createNodeInPlace g parent ident nf.x nf.y nf.w nf.h props 0 0 nf.edgesCount
        let se := g.nodes.size
        ((⟨se - 1⟩, g.ports.size, g.labels.size, se), g)
      modI (·.addLeafNode id n path firstPort firstLabel subtreeEnd)
      return n
    else
      let childCap := match nf.childrenArr with | some cs => cs.size | none => 0
      let portCap := match nf.portsArr with | some ps => ps.size | none => 0
      let (n, firstPort) ← modifyGetThe ElkGraph fun g =>
        let g := createNodeInPlace g parent ident nf.x nf.y nf.w nf.h props childCap portCap nf.edgesCount
        ((⟨g.nodes.size - 1⟩, g.ports.size), g)
      modI (·.addNodeStart id n path firstPort)
      if let some ports := nf.portsArr then
        for h : i in [0:ports.size] do
          let portObj := ports[i]
          if portObj.isObj then
            transformPortFast portObj n (.child path Key.ports i) hasDefaults
      let firstLabel := (← getG).labels.size
      modI (·.modifyIndex (·.setNodeFirstLabel n.idx firstLabel))
      if let some labels := nf.labelsArr then
        transformLabelsArr labels (.node n) path hasDefaults
      if let some children := nf.childrenArr then
        if !hasDefaults then
          let sz := children.usize
          let mut i : USize := 0
          while i < sz do
            let g ← modifyGetThe ElkGraph fun g => (g, {})
            let st ← modifyGetThe ImporterState fun s => (s, {})
            let (g', st', i') := importLeafChildrenBatch children sz rfl i n path g st
            modifyThe ElkGraph fun _ => g'
            modifyThe ImporterState fun _ => st'
            i := i'
            if h : i < sz then
              let child := children.uget i (Value.lt_size_of_lt_usize_arr children i h)
              if child.isObj then
                let _ ← transformNodeFast child (.child path Key.children i.toNat) (some n) false
              i := i + 1
        else
          for h : i in [0:children.size] do
            let child := children[i]
            if child.isObj then
              let _ ← transformNodeFast child (.child path Key.children i) (some n) true
      let subtreeEnd := (← getG).nodes.size
      modI (·.modifyIndex (·.setNodeSubtreeEnd n.idx subtreeEnd))
      return n
  | _ => throwJsonImport "Every element must have an id."

/-- `transform_node` (recursively imports the children). -/
partial def transformNode (obj : Value) (path : JPath) (parent : Option NodeId) : ImportM NodeId := do
  let hasDefaults := match (← getI).defaults with | some g => !g.values.isEmpty | none => false
  transformNodeFast obj path parent hasDefaults

/-- `transform_primitive_edge_layout`: `sourcePoint`/`targetPoint`/`bendPoints` into one section. Like
Java (`optDouble` without `doubleValueValid`, unlike shapes), a non-finite coordinate (`"NaN"`,
`"Infinity"`, `1e400`) is kept. Known difference: a missing (or `null`) coordinate is a
`NullPointerException` in Java (the `Double` of `optDouble` is unboxed; Gson's `JsonNull` throws
`UnsupportedOperationException`); here a start or end point keeps its coordinate and a bend point
gets `0`. -/
def transformPrimitiveEdgeLayout (obj : Value) (m : UInt64) (e : EdgeId) : ImportM Unit := do
  let hasSource := JsonAdapter.hasKey obj "sourcePoint"
  let hasTarget := JsonAdapter.hasKey obj "targetPoint"
  let hasBend := JsonAdapter.hasKeyK m Key.bBendPoints
  if !hasSource && !hasTarget && !hasBend then return
  let sec ← ElkM.createSection (some e)
  if let some sp := JsonAdapter.optObject obj "sourcePoint" then
    if let some x ← JsonAdapter.optDouble sp Key.x then
      modG (·.modifySection sec fun s => { s with startX := x })
    if let some y ← JsonAdapter.optDouble sp Key.y then
      modG (·.modifySection sec fun s => { s with startY := y })
  if let some tp := JsonAdapter.optObject obj "targetPoint" then
    if let some x ← JsonAdapter.optDouble tp Key.x then
      modG (·.modifySection sec fun s => { s with endX := x })
    if let some y ← JsonAdapter.optDouble tp Key.y then
      modG (·.modifySection sec fun s => { s with endY := y })
  if let some bends := JsonAdapter.optArrayK obj m Key.bBendPoints Key.bendPoints then
    for b in bends do
      if b.isObj then
        let x := (← JsonAdapter.optDouble b Key.x).getD fl0p0
        let y := (← JsonAdapter.optDouble b Key.y).getD fl0p0
        modG (ElkGraphUtil.createBendPoint · sec x y)

/-- `transform_primitive_edge`: `source`/`target` (+ `sourcePort`/`targetPort`). Java reads the id of
the source node and the id of the source port before it checks either (`asId` of a missing `source`
is the id `null`, which fails with `Id must be a string or an integer: 'null'.`), then the target
the same way. The message about a missing node prints the registered id (`jsonObj.id`), the others
the `id` member's text (`jsonObj.idSave`). -/
def transformPrimitiveEdge (obj : Value) (m : UInt64) (parent : NodeId) (path : JPath) : ImportM EdgeId := do
  let e ← ElkM.createEdge (some parent)
  let id ← registerEdge e obj m path
  if let some ident ← idSaveOf obj id then
    modG (·.modifyEdge e fun x => { x with identifier := some ident })
  -- source
  let sourceId ← JsonAdapter.asId ((obj.getK m Key.bSource Key.source).getD .null)
  let sourceNode? := (← getI).nodeIdMap.get? sourceId
  let sourcePort ← match obj.getK m Key.bSourcePort Key.sourcePort with
    | some pv => do
      let pid ← JsonAdapter.asId pv
      pure ((← getI).portIdMap.get? pid)
    | none => pure none
  let some sourceNode := sourceNode? |
    throwJsonImport s!"An edge must have a source node (edge id: '{id.asString}')."
  match sourcePort with
  | some p =>
    if ((← getG).port p).parent != some sourceNode then
      throwEdgeImport "The source port of an edge must be a port of the edge's source node" obj id
    ElkM.addEdgeSource e (.port p)
  | none => ElkM.addEdgeSource e (.node sourceNode)
  -- target
  let targetId ← JsonAdapter.asId ((obj.getK m Key.bTarget Key.target).getD .null)
  let targetNode? := (← getI).nodeIdMap.get? targetId
  let targetPort ← match obj.getK m Key.bTargetPort Key.targetPort with
    | some pv => do
      let pid ← JsonAdapter.asId pv
      pure ((← getI).portIdMap.get? pid)
    | none => pure none
  let some targetNode := targetNode? |
    throwJsonImport s!"An edge must have a target node (edge id: '{id.asString}')."
  match targetPort with
  | some p =>
    if ((← getG).port p).parent != some targetNode then
      throwEdgeImport "The target port of an edge must be a port of the edge's target node" obj id
    ElkM.addEdgeTarget e (.port p)
  | none => ElkM.addEdgeTarget e (.node targetNode)
  let edge := (← getG).edge e
  if edge.sources.isEmpty || edge.targets.isEmpty then
    throwEdgeImport "An edge must have at least one source and one target" obj id
  if ← hasProperties obj m then
    let props ← transformProperties obj m edge.props
    modG (·.modifyEdge e fun x => { x with props })
  transformPrimitiveEdgeLayout obj m e
  let firstLabel := (← getG).labels.size
  modI (·.modifyIndex (·.setEdgeFirstLabel e.idx firstLabel))
  transformLabels obj m (.edge e) path
  return e

/-- `fill_edge_section_coordinates`: like Java (`optDouble` without `doubleValueValid`, unlike shapes),
a non-finite coordinate is kept. Known difference: a missing (or `null`) coordinate is Java's
`NullPointerException` (see `transformPrimitiveEdgeLayout`); here a start or end point keeps its
coordinate and a bend point gets `0`. -/
def fillEdgeSectionCoordinates (obj : Value) (m : UInt64) (sec : SectionId) : ImportM Unit := do
  let some sp := JsonAdapter.optObjectK obj m Key.bStartPoint Key.startPoint | throwJsonImport "All edge sections need a start point."
  let some ep := JsonAdapter.optObjectK obj m Key.bEndPoint Key.endPoint | throwJsonImport "All edge sections need an end point."
  if let some x ← JsonAdapter.optDouble sp Key.x then
    modG (·.modifySection sec fun s => { s with startX := x })
  if let some y ← JsonAdapter.optDouble sp Key.y then
    modG (·.modifySection sec fun s => { s with startY := y })
  if let some x ← JsonAdapter.optDouble ep Key.x then
    modG (·.modifySection sec fun s => { s with endX := x })
  if let some y ← JsonAdapter.optDouble ep Key.y then
    modG (·.modifySection sec fun s => { s with endY := y })
  if let some bends := JsonAdapter.optArrayK obj m Key.bBendPoints Key.bendPoints then
    for b in bends do
      if b.isObj then
        let x := (← JsonAdapter.optDouble b Key.x).getD fl0p0
        let y := (← JsonAdapter.optDouble b Key.y).getD fl0p0
        modG (ElkGraphUtil.createBendPoint · sec x y)

/-- Java `String.hashCode()`: over the UTF-16 code units. -/
private def javaStringHashCode (s : String) : UInt32 :=
  s.foldl (fun (h : UInt32) (c : Char) =>
    let v : UInt32 := c.val
    if v < 0x10000 then h * 31 + v
    else
      let u : UInt32 := v - 0x10000
      let hi : UInt32 := 0xD800 + u.shiftRight 10
      let lo : UInt32 := 0xDC00 + u.land 0x3FF
      (h * 31 + hi) * 31 + lo) (0 : UInt32)

/-- `hashCode()` of the Java id object: `String.hashCode()` or the `Integer` value. -/
private def jsonIdJavaHashCode : JsonId → UInt32
  | .str s => javaStringHashCode s
  | .int i => (i % 4294967296).toNat.toUInt32

/-- Java `throw formatError("Referenced edge section does not exist: " + id + " (edge id: '" + idSave
+ "').")` of `transformEdgeSections` for the section with the referenced ids `ids`, at least one of
which names no section. Java keeps the ids of a section in a Guava `HashMultimap`, whose value set is
a `HashSet` created for 2 values (4 bins, doubled whenever it gets more than 3/4 full): Java reports
the first missing id of that set's iteration order, the bin order `spread(hashCode) & (bins - 1)` and
insertion order within a bin (no bin of so few entries becomes a tree). Only the first section (in
document order) with a missing id is reported; Java walks the sections in the identity hash order of
the `ElkEdgeSection` objects, which differs from run to run. -/
@[noinline] private def throwMissingSectionRef {α : Type} (st : ImporterState) (ids : Array JsonId)
    (obj : Value) (id : JsonId) : ImportM α := do
  let mut distinct : Array JsonId := #[]
  for i in ids do
    if !distinct.contains i then distinct := distinct.push i
  let mut bins : UInt32 := 4
  while distinct.size.toUInt32 * 4 > bins * 3 do bins := bins * 2
  let binOf := fun (i : JsonId) => let h := jsonIdJavaHashCode i; (h.xor (h.shiftRight 16)).land (bins - 1)
  let ordered := stableSort distinct fun a b => compare (binOf a) (binOf b)
  let missing := (ordered.find? fun i => !(st.sectionIdMap.contains i)).getD (ids[0]!)
  throwEdgeImport s!"Referenced edge section does not exist: {missing.asString}" obj id

/-- `transform_edge_sections` (`id`: the edge's registered id, for the messages). -/
def transformEdgeSections (obj : Value) (m : UInt64) (e : EdgeId) (id : JsonId) : ImportM Unit := do
  -- without a `sections` array the edge has no sections (they are only created below)
  let some sections := JsonAdapter.optArrayK obj m Key.bSections Key.sections | return
  let mut incomingIds : Array (SectionId × Array JsonId) := #[]
  let mut outgoingIds : Array (SectionId × Array JsonId) := #[]
  do
    let edgePath := pathGet (← getI).edgePath e.idx
    for h : i in [0:sections.size] do
      let secObj := sections[i]
      if !secObj.isObj then continue
      let secPath := JPath.child edgePath Key.sections i
      let sm := secObj.keyMaskOf
      let sec ← ElkM.createSection (some e)
      let id ← registerSection sec secObj sm secPath
      if let some ident ← idSaveOf secObj id then
        modG (·.modifySection sec fun x => { x with identifier := some ident })
      fillEdgeSectionCoordinates secObj sm sec
      if let some shapeId ← JsonAdapter.optStringK secObj sm Key.bIncomingShape Key.incomingShape then
        let shape ← shapeById (.str shapeId)
        modG (·.modifySection sec fun x => { x with incomingShape := some shape })
      if let some shapeId ← JsonAdapter.optStringK secObj sm Key.bOutgoingShape Key.outgoingShape then
        let shape ← shapeById (.str shapeId)
        modG (·.modifySection sec fun x => { x with outgoingShape := some shape })
      if let some ids := JsonAdapter.optArrayK secObj sm Key.bIncomingSections Key.incomingSections then
        let mut arr : Array JsonId := #[]
        for v in ids do arr := arr.push (← JsonAdapter.asId v)
        incomingIds := incomingIds.push (sec, arr)
      if let some ids := JsonAdapter.optArrayK secObj sm Key.bOutgoingSections Key.outgoingSections then
        let mut arr : Array JsonId := #[]
        for v in ids do arr := arr.push (← JsonAdapter.asId v)
        outgoingIds := outgoingIds.push (sec, arr)
      let props ← transformAuthoredProperties secObj sm ((← getG).edgeSection sec).props
      modG (·.modifySection sec fun x => { x with props })
  let st ← getI
  for (sec, ids) in incomingIds do
    let mut resolved : Array SectionId := #[]
    for ref in ids do
      let some r := st.sectionIdMap.get? ref | throwMissingSectionRef st ids obj id
      resolved := resolved.push r
    for r in resolved do
      modG (·.modifySection sec fun x => if x.incomingSections.contains r then x else { x with incomingSections := x.incomingSections.push r })
      modG (·.modifySection r fun x => if x.outgoingSections.contains sec then x else { x with outgoingSections := x.outgoingSections.push sec })
  for (sec, ids) in outgoingIds do
    let mut resolved : Array SectionId := #[]
    for ref in ids do
      let some r := st.sectionIdMap.get? ref | throwMissingSectionRef st ids obj id
      resolved := resolved.push r
    for r in resolved do
      modG (·.modifySection sec fun x => if x.outgoingSections.contains r then x else { x with outgoingSections := x.outgoingSections.push r })
      modG (·.modifySection r fun x => if x.incomingSections.contains sec then x else { x with incomingSections := x.incomingSections.push sec })
  let g ← getG
  let edge := g.edge e
  if edge.isConnected && !edge.isHyperedge && edge.sections.size == 1 then
    let sec := edge.sections[0]!
    let s := g.edgeSection sec
    if s.incomingShape.isNone && s.outgoingShape.isNone then
      let source := edge.sources[0]!
      let target := edge.targets[0]!
      modG (·.modifySection sec fun x => { x with incomingShape := some source, outgoingShape := some target })

/-- `transform_edge`: `sources`/`targets` edge with optional sections. -/
def transformEdge (obj : Value) (m : UInt64) (parent : NodeId) (path : JPath) : ImportM EdgeId := do
  let e ← ElkM.createEdge (some parent)
  let id ← registerEdge e obj m path
  if let some ident ← idSaveOf obj id then
    modG (·.modifyEdge e fun x => { x with identifier := some ident })
  if let some sources := JsonAdapter.optArrayK obj m Key.bSources Key.sources then
    for v in sources do
      let shape ← shapeById (← JsonAdapter.asId v)
      ElkM.addEdgeSource e shape
  if let some targets := JsonAdapter.optArrayK obj m Key.bTargets Key.targets then
    for v in targets do
      let shape ← shapeById (← JsonAdapter.asId v)
      ElkM.addEdgeTarget e shape
  let edge := (← getG).edge e
  if edge.sources.isEmpty || edge.targets.isEmpty then
    throwEdgeImport "An edge must have at least one source and one target" obj id
  if ← hasProperties obj m then
    let props ← transformProperties obj m edge.props
    modG (·.modifyEdge e fun x => { x with props })
  transformEdgeSections obj m e id
  let firstLabel := (← getG).labels.size
  modI (·.modifyIndex (·.setEdgeFirstLabel e.idx firstLabel))
  transformLabels obj m (.edge e) path
  return e

/-- Looks up a string shape id in `st.nodeIdMap` then `st.portIdMap` (pure, zero error alloc on hit). -/
@[inline] private def shapeByStr? (st : ImporterState) (s : String) : Option ConnectableId :=
  let key : JsonId := .str s
  match st.nodeIdMap.get? key with
  | some n => some (.node n)
  | none => (st.portIdMap.get? key).map ConnectableId.port

/-- Tight tail-recursive batch loop over consecutive simple string-id 1-source 1-target edges
(`!hasDefaults`, no options/sections/labels) directly on exclusive `(g, st)`. Stops at the first
edge requiring the full path or error reporting and returns its index (or `sz` when done). -/
private partial def importSimpleEdgesBatch (edges : Array Value) (sz : USize) (hsz : sz = edges.usize)
    (i : USize) (parent : NodeId) (nodePath : JPath) (g : ElkGraph) (st : ImporterState) :
    ElkGraph × ImporterState × USize :=
  if h : i < sz then
    match edges.uget i (Value.lt_size_of_lt_usize_arr edges i (hsz ▸ h)) with
    | .obj ekvs =>
      let ef := scanEdgeFieldsRec ekvs ekvs.usize rfl 0 0 none none none false false
      if ef.hasSourcesOrTargets && !ef.hasExtra then
        match ef.idVal, ef.sourcesArr, ef.targetsArr with
        | some (.str eid), some srcs, some tgts =>
          if hs : srcs.size == 1 then
            if ht : tgts.size == 1 then
              match srcs[0]'(by simp at hs; omega), tgts[0]'(by simp at ht; omega) with
              | .str srcStr, .str tgtStr =>
                match shapeByStr? st srcStr, shapeByStr? st tgtStr with
                | some srcShape, some tgtShape =>
                  let g := createSimpleEdgeInPlace g parent (some eid) srcShape tgtShape
                  let e : EdgeId := ⟨g.edges.size - 1⟩
                  let fl := g.labels.size
                  let st := st.addEdgeFull (.str eid) e (.child nodePath Key.edges i.toNat) (some parent) fl
                  importSimpleEdgesBatch edges sz hsz (i + 1) parent nodePath g st
                | _, _ => (g, st, i)
              | _, _ => (g, st, i)
            else (g, st, i)
          else (g, st, i)
        | _, _, _ => (g, st, i)
      else (g, st, i)
    | _ => importSimpleEdgesBatch edges sz hsz (i + 1) parent nodePath g st
  else (g, st, i)

/-- Advances past consecutive edge-free, child-free child objects in `transformEdgesOf` (`regular`),
recording `nodeFirstEdge` directly on exclusive `st` without per-child `IO.Ref` traffic. -/
private partial def skipLeafEdgesChildrenBatch (children : Array Value) (sz : USize) (hsz : sz = children.usize)
    (i : USize) (next edgesSize : Nat) (st : ImporterState) : ImporterState × USize × Nat :=
  if h : i < sz then
    match children.uget i (Value.lt_size_of_lt_usize_arr children i (hsz ▸ h)) with
    | .obj kvs =>
      let (e?, c?) := findEdgesAndChildrenLoop kvs kvs.usize rfl 0 false false none none
      if e?.isNone && c?.isNone then
        let next' := st.index.nodeSubtreeEnd.getD next (next + 1)
        let st := st.modifyIndex (·.setNodeFirstEdge next edgesSize)
        skipLeafEdgesChildrenBatch children sz hsz (i + 1) next' edgesSize st
      else (st, i, next)
    | _ => skipLeafEdgesChildrenBatch children sz hsz (i + 1) next edgesSize st
  else (st, i, next)

mutual

/-- `transform_edges` of the node object `obj` (node `node`): its edges, then recursively those of
its children. With `regular` (`ElemIndex.regular`: the node ids are unique) the child objects are
the nodes `node + 1, …` in preorder (what the id lookup of `transformEdges` finds), otherwise they
are looked up by id. -/
partial def transformEdgesOf (obj : Value) (node : NodeId) (regular : Bool) : ImportM Unit := do
  let firstEdge := (← getG).edges.size
  modI (·.modifyIndex (·.setNodeFirstEdge node.idx firstEdge))
  let (edges?, children?) := match obj with
    | .obj kvs => findEdgesAndChildrenLoop kvs kvs.usize rfl 0 false false none none
    | _ => (none, none)
  if let some edges := edges? then
    if !edges.isEmpty then
      let st0 ← getI
      let nodePath := pathGet st0.nodePath node.idx
      let hasDefaults := match st0.defaults with | some g => !g.values.isEmpty | none => false
      let sz := edges.usize
      let mut i : USize := 0
      while i < sz do
        if !hasDefaults then
          let g ← modifyGetThe ElkGraph fun g => (g, {})
          let st ← modifyGetThe ImporterState fun s => (s, {})
          let (g', st', i') := importSimpleEdgesBatch edges sz rfl i node nodePath g st
          modifyThe ElkGraph fun _ => g'
          modifyThe ImporterState fun _ => st'
          i := i'
        if h : i < sz then
          let edgeObj := edges.uget i (Value.lt_size_of_lt_usize_arr edges i h)
          match edgeObj with
          | .obj ekvs =>
            let edgePath := JPath.child nodePath Key.edges i.toNat
            let em := Value.keyMask ekvs
            let e ← if JsonAdapter.hasKeyK em Key.bSources || JsonAdapter.hasKeyK em Key.bTargets then
                transformEdge edgeObj em node edgePath
              else
                transformPrimitiveEdge edgeObj em node edgePath
            ElkM.updateContainment e
          | _ => pure ()
          i := i + 1
  if let some children := children? then
    if regular then
      let sz := children.usize
      let mut i : USize := 0
      let mut next := node.idx + 1
      while i < sz do
        let edgesSize := (← getG).edges.size
        let (i', next') ← modifyGetThe ImporterState fun st =>
          let (st', i', next') := skipLeafEdgesChildrenBatch children sz rfl i next edgesSize st
          ((i', next'), st')
        i := i'
        next := next'
        if h : i < sz then
          let child := children.uget i (Value.lt_size_of_lt_usize_arr children i h)
          if child.isObj then
            transformEdgesOf child { idx := next } true
            next := (← getI).index.nodeSubtreeEnd.getD next (next + 1)
          i := i + 1
    else
      for child in children do
        if child.isObj then transformEdges child

/-- `transform_edges`: edges of a node and, recursively, of its children. -/
partial def transformEdges (obj : Value) : ImportM Unit := do
  let nodeId ← JsonAdapter.getId obj
  let some node := (← getI).nodeIdMap.get? nodeId |
    throwJsonImport s!"Unable to find elk node for json object '{(← JsonAdapter.idSave obj).getD "null"}' Panic!"
  transformEdgesOf obj node false

end

/-- Numbers of node, port, edge and label objects of a document (what the importer will register). -/
structure ElemCounts where
  nodes : Nat := 0
  ports : Nat := 0
  edges : Nat := 0
  labels : Nat := 0

/-- Counts object elements in `xs[i:]`. -/
private partial def countObjectsU (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (acc : Nat) : Nat :=
  if h : i < sz then
    let acc := if (xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h))).isObj then acc + 1 else acc
    countObjectsU xs sz hsz (i + 1) acc
  else acc

/-- Counts `labels` objects inside an element object's entry array (for ports/edges). -/
private partial def countLabelsInObj (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) : Nat :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    if kv.1 == Key.labels then
      match kv.2 with
      | .arr ls => countObjectsU ls ls.usize rfl 0 0
      | _ => 0
    else countLabelsInObj kvs sz hsz (i + 1)
  else 0

/-- Counts port or edge objects AND their labels in `xs[i:]`. -/
private partial def countElemsAndLabels (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (elems labels : Nat) : Nat × Nat :=
  if h : i < sz then
    match xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h)) with
    | .obj kvs =>
      countElemsAndLabels xs sz hsz (i + 1) (elems + 1) (labels + countLabelsInObj kvs kvs.usize rfl 0)
    | _ => countElemsAndLabels xs sz hsz (i + 1) elems labels
  else (elems, labels)

/-- Single-pass scan of a node's `kvs` for `ports`, `edges`, `labels` and `children` (first occurrence).
Filters by byte length (`5`, `6`, `8`) before string equality so `"id"`, `"x"`, `"y"`, etc. skip in
one compare. -/
private partial def scanNodeCountFields (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize)
    (i : USize) (seen : UInt8) (ports edges labels : Nat) (children? : Option (Array Value)) :
    Nat × Nat × Nat × Option (Array Value) :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let k := kv.1
    let len := Utf8.usize k
    if len == 5 then
      if seen &&& 1 == 0 && k == Key.ports then
        let (p, l) := match kv.2 with | .arr xs => countElemsAndLabels xs xs.usize rfl 0 0 0 | _ => (0, 0)
        scanNodeCountFields kvs sz hsz (i + 1) (seen ||| 1) (ports + p) edges (labels + l) children?
      else if seen &&& 2 == 0 && k == Key.edges then
        let (e, l) := match kv.2 with | .arr xs => countElemsAndLabels xs xs.usize rfl 0 0 0 | _ => (0, 0)
        scanNodeCountFields kvs sz hsz (i + 1) (seen ||| 2) ports (edges + e) (labels + l) children?
      else scanNodeCountFields kvs sz hsz (i + 1) seen ports edges labels children?
    else if len == 6 then
      if seen &&& 4 == 0 && k == Key.labels then
        let l := match kv.2 with | .arr xs => countObjectsU xs xs.usize rfl 0 0 | _ => 0
        scanNodeCountFields kvs sz hsz (i + 1) (seen ||| 4) ports edges (labels + l) children?
      else scanNodeCountFields kvs sz hsz (i + 1) seen ports edges labels children?
    else if len == 8 then
      if seen &&& 8 == 0 && k == Key.children then
        let c? := match kv.2 with | .arr xs => some xs | _ => none
        scanNodeCountFields kvs sz hsz (i + 1) (seen ||| 8) ports edges labels c?
      else scanNodeCountFields kvs sz hsz (i + 1) seen ports edges labels children?
    else scanNodeCountFields kvs sz hsz (i + 1) seen ports edges labels children?
  else (ports, edges, labels, children?)

mutual

/-- `ElemCounts` of the node object `obj` and its children added to `acc`. -/
partial def countElements (obj : Value) (acc : ElemCounts) : ElemCounts :=
  match obj with
  | .obj kvs =>
    let (ports, edges, labels, children?) := scanNodeCountFields kvs kvs.usize rfl 0 0 0 0 0 none
    let acc := { nodes := acc.nodes + 1, ports := acc.ports + ports, edges := acc.edges + edges,
                 labels := acc.labels + labels }
    match children? with
    | some xs => countChildren xs xs.usize rfl 0 acc
    | none => acc
  | _ => { acc with nodes := acc.nodes + 1 }

/-- `countElements` of the objects of `xs` from `i` on. -/
partial def countChildren (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (acc : ElemCounts) : ElemCounts :=
  if h : i < sz then
    let v := xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h))
    countChildren xs sz hsz (i + 1) (if v.isObj then countElements v acc else acc)
  else acc

end

/-- `transform`: imports a whole document (the root must be an object). -/
def transform (root : Value) : ImportM NodeId := do
  -- pre-size id maps, element tables, ElemIndex and empty ElkGraph arenas up front (no growth copies)
  let counts := countElements root {}
  modI fun s => ImporterState.withCapacity root s.defaults counts.nodes counts.ports counts.edges counts.labels
  modG fun g => preallocGraph g counts.nodes counts.ports counts.edges counts.labels
  if !root.isObj then throwJsonImport "Top-level element of the graph must be a json object."
  let hasDefaults := match (← getI).defaults with | some g => !g.values.isEmpty | none => false
  let n ← transformNodeFast root .root none hasDefaults
  modI fun s => { s with rootNode := some n }
  -- two nodes with the same JSON id: `transformEdges` attaches the edges of both objects to the node
  -- registered last (`ElemIndex.regular`)
  if (← getI).nodeIdMap.size != (← getG).nodes.size then modI (·.modifyIndex ElemIndex.markIrregular)
  if (← getI).index.regular then transformEdgesOf root n true else transformEdges root
  return n

end JsonImporter

end Elk.Json
