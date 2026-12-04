import Elk.Json.TransferLayout
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# Layout transfer as an overlay (`org.eclipse.elk.graph.json.JsonImporter`, part 4)

`JsonImporter.transferLayout` writes every result into the JSON document through its path from the
root (a walk down the document per write, and new number/section objects that the printer then
reads and frees). `transferLayoutOverlay` runs the same computation in the same order (same
coordinate tables, compaction records and errors) but keeps the results in flat tables
(`Overlay`): the final `x`/`y`/`width`/`height` of every shape and the sections, junction points and
container of every edge. The document stays as it was imported. `OverlayPrinter` then prints the
document with the results in place (no intermediate tree), and `Overlay.materialize` builds the
document `transferLayout` would have produced (pretty/sorted output and the test reference).

Applying the results needs the element of every JSON object: `ElemIndex` (recorded by the importer)
gives the ids of the elements of an object's `ports`/`labels`/`edges` arrays and the node preorder of
`children`. Writes of one element only touch its own object (`transferLayout` replaces or appends
the first member of a key, removes the first `sections` member), so they can be applied in document
order. The overlay is not used (`Overlay.ok` false, `transferLayout` runs instead) when the parent
size corrections (`fixParentWidthsForCompactedPassthroughNodes`, `fix…Heights…`, which read the
rewritten document) apply, when two nodes share an id, or when a section's path is not in its
edge's `sections` array.
-/
/-! Float literals as global constants (FL, PLAN §7.1 items 17, 22). -/
private def EPS9 : Float := 1e-9
private def FOUR : Float := 4.0

namespace Elk.Json

open Elk Elk.Graph Elk.Core Elk.Core.Util Elk.Core.Math Elk.Core.Options Elk.Core.Data
open ImportM

/-- One edge section as `transfer_layout_edge` writes it: the input section object (`base`, its
index in the edge's first `sections` array) or a new `{"id": …}` object (the section's identifier
`ident`, else `<edge id>_s<index>`), with
`startPoint`, `endPoint`, `bendPoints` (when there are any), `incomingShape`/`outgoingShape` (when
the shape has a JSON id) and `incomingSections`/`outgoingSections` (when the section has any) set
in this order. -/
structure SectionOut where
  base : Option Nat
  ident : Option String
  index : Nat
  sx : Float
  sy : Float
  ex : Float
  ey : Float
  /-- Bend points as `x₀, y₀, x₁, y₁, …`. -/
  bends : FloatArray
  inShape : Option JsonId
  outShape : Option JsonId
  inSecs : Option (Array JsonId)
  outSecs : Option (Array JsonId)

instance : Inhabited SectionOut :=
  ⟨{ base := none, ident := none, index := 0, sx := 0, sy := 0, ex := 0, ey := 0, bends := .empty, inShape := none,
     outShape := none, inSecs := none, outSecs := none }⟩

/-- The id of a new section object: the section's identifier, else `<edgeId>_s<index>`. -/
def SectionOut.fallbackId (so : SectionOut) (edgeId : String) : String :=
  so.ident.getD s!"{edgeId}_s{so.index}"

/-- The writes of `transfer_layout_edge` into an edge object, in this order: `sections` (the first
member removed, then set; only when `sections` is not empty), `junctionPoints` (`x₀, y₀, …`) and
`container`. `edgeId` is the edge's JSON id as a string (`""` without one); `hasBase` records
whether any section references an input `sections` array element. -/
structure EdgeOut where
  edgeId : String
  sections : Array SectionOut
  junction : Option FloatArray
  container : Option String
  hasBase : Bool := false
  deriving Inhabited

/-- The results of `transferLayoutOverlay`. Shapes use the dense index of `TransferTables` (nodes,
then ports, then labels); `done` marks the transferred ones. -/
structure Overlay where
  sx : FloatArray
  sy : FloatArray
  sw : FloatArray
  sh : FloatArray
  done : ByteArray
  edges : Array (Option EdgeOut)
  /-- Cleared when the overlay cannot reproduce `transferLayout` (see the module doc). -/
  ok : Bool

instance : Inhabited Overlay := ⟨⟨.empty, .empty, .empty, .empty, .empty, #[], false⟩⟩

namespace Overlay

/-- An empty overlay for `shapes` shapes and `edges` edges (four unshared zero-initialised
`FloatArray`s and an unshared `ByteArray`, no intermediate boxed arrays or CoW copies). -/
def create (shapes edges : Nat) : Overlay :=
  ⟨mkZeroFloatArray shapes, mkZeroFloatArray shapes, mkZeroFloatArray shapes, mkZeroFloatArray shapes,
   mkZeroByteArray shapes, Array.replicate edges none, true⟩

/-- `transfer_xywh_to_json` of the shape with dense index `i`. (`@[noinline]` + constructor-match
resets `o` before mutating the five tables so every table stays RC=1 in place.) -/
@[noinline] def setShape (o : Overlay) (i : Nat) (x y w h : Float) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx.set! i x, sy.set! i y, sw.set! i w, sh.set! i h, done.set! i 1, edges, ok⟩

/-- Sets `x` of shape `i`. -/
@[noinline] def setX (o : Overlay) (i : Nat) (v : Float) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx.set! i v, sy, sw, sh, done, edges, ok⟩

/-- Sets `y` of shape `i`. -/
@[noinline] def setY (o : Overlay) (i : Nat) (v : Float) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx, sy.set! i v, sw, sh, done, edges, ok⟩

/-- Sets `width` of shape `i`. -/
@[noinline] def setW (o : Overlay) (i : Nat) (v : Float) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx, sy, sw.set! i v, sh, done, edges, ok⟩

/-- Sets `height` of shape `i`. -/
@[noinline] def setH (o : Overlay) (i : Nat) (v : Float) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx, sy, sw, sh.set! i v, done, edges, ok⟩

/-- Records the writes into edge `i`. -/
@[noinline] def setEdge (o : Overlay) (i : Nat) (e : EdgeOut) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, ok⟩ => ⟨sx, sy, sw, sh, done, edges.set! i (some e), ok⟩

/-- Clears `ok`. -/
@[noinline] def markBad (o : Overlay) : Overlay :=
  match o with
  | ⟨sx, sy, sw, sh, done, edges, _⟩ => ⟨sx, sy, sw, sh, done, edges, false⟩

/-- Whether shape `i` was transferred. -/
@[inline] def isDone (o : Overlay) (i : Nat) : Bool := o.done.get! i == 1

end Overlay

/-- The overlay transfer: the overlay over the importer monad. -/
abbrev OverlayM := StateRefT Overlay ImportM

namespace JsonImporter

/-! Isolated RC=1 table updaters on `ImporterState` (so `st.tables` is never copied). -/

@[noinline] private def tablesSetShapeAt (t : TransferTables) (i : Nat) (gx gy : Float)
    (sm : ShapeCoords) (em : EdgeCoords) : TransferTables :=
  t.setShape i gx gy sm em

@[noinline] private def tablesSetModesAt (t : TransferTables) (i : Nat)
    (sm : ShapeCoords) (em : EdgeCoords) : TransferTables :=
  t.setModes i sm em

@[noinline] private def stateSetShape (st : ImporterState) (i : Nat) (gx gy : Float)
    (sm : ShapeCoords) (em : EdgeCoords) : ImporterState :=
  st.modifyTables fun t => tablesSetShapeAt t i gx gy sm em

@[noinline] private def stateSetModes (st : ImporterState) (i : Nat)
    (sm : ShapeCoords) (em : EdgeCoords) : ImporterState :=
  st.modifyTables fun t => tablesSetModesAt t i sm em

/-- `objectAt` directly on `model` without touching `ImportM`. -/
private def objectAtModel (model : Value) (path : JsonPath) : IO Value :=
  match model.getAtFrom path 0 with
  | some v@(.obj _) => pure v
  | some _ => throwJsonImport "Expected JSON object."
  | none => throwJsonImport "JSON pointer did not resolve."

/-- The index `j` of a section path `child edgePath sections j`. -/
private def sectionIndexIn (edgePath sp : JPath) : Option Nat :=
  match sp with
  | .child p k j => if k == Key.sections && p == edgePath then some j else none
  | _ => none

/-- `adjustXForShiftedEastPort` on a state read once. -/
@[inline] private def shiftedEastX (st : ImporterState) (shape : ConnectableId) (x : Float) : Float :=
  match shape with
  | .port p => match st.shiftedEastPortXDelta.get? p with
    | some d => x - d
    | none => x
  | .node _ => x

/-- `adjustYForShiftedSouthPort` on a state read once. -/
@[inline] private def shiftedSouthY (st : ImporterState) (shape : ConnectableId) (y : Float) : Float :=
  match shape with
  | .port p => match st.shiftedSouthPortYDelta.get? p with
    | some d => y - d
    | none => y
  | .node _ => y

@[inline] private def idByElement (st : ImporterState) : ConnectableId → Option JsonId
  | .node n => tableGet? st.nodeIds n.idx
  | .port p => tableGet? st.portIds p.idx

/-- Pushes `xs[i:]` onto `stack` (`USize` tail-recursive loop, zero `forIn` tuple allocs). -/
private partial def pushAllNodesU (xs : Array NodeId) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (stack : Array NodeId) : Array NodeId :=
  if h : i < sz then
    pushAllNodesU xs sz hsz (i + 1) (stack.push (xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h))))
  else stack

/-- Copies and adjusts bend points into a flat `FloatArray` (`USize` loop, zero `IO`/boxed floats). -/
private partial def copyBendsLoop (bends : Array KVector) (sz : USize) (hsz : sz = bends.usize)
    (i : USize) (adj : EdgeAdjust) (identity : Bool) (out : FloatArray) : FloatArray :=
  if h : i < sz then
    let b := bends.uget i (Value.lt_size_of_lt_usize_arr bends i (hsz ▸ h))
    let out :=
      if identity then (out.push b.x).push b.y
      else (out.push (adj.adjXPure b.x)).push (adj.adjYPure b.y)
    copyBendsLoop bends sz hsz (i + 1) adj identity out
  else out

/-- Builds a single `SectionOut` plus `(hasBase, bad)` flags in pure code (no `IO`/boxed floats). -/
@[inline] private def buildSectionOut (g : ElkGraph) (st : ImporterState) (path : JPath)
    (adj : EdgeAdjust) (identity hasPortShifts isSelfLoop : Bool) (sec : SectionId) (idx : Nat) :
    SectionOut × Bool × Bool :=
  let s := g.edgeSection sec
  let (base, hb, bad) : Option Nat × Bool × Bool :=
    match pathGet st.sectionPath sec.idx with
    | .missing => (none, false, false)
    | sp =>
      match sectionIndexIn path sp with
      | some j => (some j, true, false)
      | none => (none, false, true)
  let startX := if identity then s.startX else adj.adjXPure s.startX
  let startY := if identity then s.startY else adj.adjYPure s.startY
  let endX := if identity then s.endX else adj.adjXPure s.endX
  let endY := if identity then s.endY else adj.adjYPure s.endY
  let (startX, startY, endX, endY) :=
    if hasPortShifts && !isSelfLoop then
      let (startX, startY) := match s.incomingShape with
        | some shape => (shiftedEastX st shape startX, shiftedSouthY st shape startY)
        | none => (startX, startY)
      let (endX, endY) := match s.outgoingShape with
        | some shape => (shiftedEastX st shape endX, shiftedSouthY st shape endY)
        | none => (endX, endY)
      (startX, startY, endX, endY)
    else (startX, startY, endX, endY)
  let bends : FloatArray :=
    if s.bendPoints.isEmpty then .empty
    else copyBendsLoop s.bendPoints s.bendPoints.usize rfl 0 adj identity (.emptyWithCapacity (2 * s.bendPoints.size))
  let inShape := s.incomingShape.bind (idByElement st)
  let outShape := s.outgoingShape.bind (idByElement st)
  let inSecs := if s.incomingSections.isEmpty then none
    else some (s.incomingSections.filterMap fun sid => tableGet? st.sectionIds sid.idx)
  let outSecs := if s.outgoingSections.isEmpty then none
    else some (s.outgoingSections.filterMap fun sid => tableGet? st.sectionIds sid.idx)
  ({ base, ident := s.identifier, index := idx, sx := startX, sy := startY, ex := endX, ey := endY,
     bends, inShape, outShape, inSecs, outSecs }, hb, bad)

/-- Tail-recursive `USize` loop building `sections[i:]` for multi-section edges. -/
private partial def buildSectionsLoop (g : ElkGraph) (st : ImporterState) (path : JPath)
    (adj : EdgeAdjust) (identity hasPortShifts isSelfLoop : Bool)
    (secs : Array SectionId) (sz : USize) (hsz : sz = secs.usize) (i : USize)
    (hasBase bad : Bool) (out : Array SectionOut) : Array SectionOut × Bool × Bool :=
  if h : i < sz then
    let sec := secs.uget i (Value.lt_size_of_lt_usize_arr secs i (hsz ▸ h))
    let (so, hb, b) := buildSectionOut g st path adj identity hasPortShifts isSelfLoop sec i.toNat
    buildSectionsLoop g st path adj identity hasPortShifts isSelfLoop secs sz hsz (i + 1)
      (hasBase || hb) (bad || b) (out.push so)
  else (out, hasBase, bad)

/-- Slow path for nodes with ports (reads JSON options, runs `nodeCompaction` and compaction updates). -/
@[noinline] private def overlayNodeWithPorts (g : ElkGraph) (n : NodeId) (node : ElkNode) (path : JPath)
    (gx gy ax ay : Float) (sm : ShapeCoords) (em : EdgeCoords)
    (st : ImporterState) (ov : Overlay) : IO (ImporterState × Overlay) := do
  let i := n.idx
  let jsonObj ← objectAtModel st.model path.segs
  let c := nodeCompaction jsonObj g node st.rootIncludeChildrenHint
  let mut st := stateSetShape st i gx gy sm em
  let mut ov := ov.setShape i ax ay node.width node.height
  let nodeWidth := c.nodeWidth
  let nodeHeight := c.nodeHeight
  if (c.insideSelfLoop || c.passthrough) && nodeWidth > FOUR then
    let delta := nodeWidth - FOUR
    st := { st with insideSelfLoopNodeXDelta := st.insideSelfLoopNodeXDelta.insert n delta }
    if let some p := node.parent then
      if c.passthrough then
        st := { st with passthroughCompactedParentKeys := st.passthroughCompactedParentKeys.push p }
      else if c.insideSelfLoop then
        if (g.node p).children.size == 1 then
          st := { st with passthroughCompactedParentKeys := st.passthroughCompactedParentKeys.push p }
    ov := ov.setW i FOUR
  if c.vertical && nodeHeight > FOUR then
    let delta := nodeHeight - FOUR
    st := { st with compactedVerticalNodeYDelta := st.compactedVerticalNodeYDelta.insert n delta }
    if let some p := node.parent then
      st := { st with verticalCompactedParentKeys := st.verticalCompactedParentKeys.push p }
    ov := ov.setH i FOUR
  if c.fixedOrderPortLabels then
    if let some compensated := recomputeFixedOrderVerticalPortSurroundingHeightOf g n then
      let current := ov.sh.get! i
      if compensated > current + EPS9 then
        ov := ov.setH i compensated
  return (st, ov)

/-- Computes `(gx, gy, sm, em, ax, ay)` of a node from `st.tables` in one read. -/
@[inline] private def computeNodeCoords (t : TransferTables) (node : ElkNode) :
    Float × Float × ShapeCoords × EdgeCoords × Float × Float :=
  match node.parent with
  | some p =>
    let px := t.globalX.get! p.idx
    let py := t.globalY.get! p.idx
    let psm := t.shapeCoords.getD p.idx .parent
    let pem := t.edgeCoords.getD p.idx .container
    let sm : ShapeCoords :=
      if node.props.isEmpty then psm
      else match node.props.get? CoreOptions.JSON_SHAPE_COORDS with
        | some .parent => .parent
        | some .root => .root
        | _ => psm
    let em : EdgeCoords :=
      if node.props.isEmpty then pem
      else match node.props.get? CoreOptions.JSON_EDGE_COORDS with
        | some .container => .container
        | some .parent => .parent
        | some .root => .root
        | _ => pem
    let gx := node.x + px
    let gy := node.y + py
    if psm == .root then (gx, gy, sm, em, gx, gy)
    else (gx, gy, sm, em, node.x, node.y)
  | none =>
    let sm : ShapeCoords :=
      if node.props.isEmpty then .parent
      else match node.props.get? CoreOptions.JSON_SHAPE_COORDS with
        | some .parent => .parent
        | some .root => .root
        | _ => .parent
    let em : EdgeCoords :=
      if node.props.isEmpty then .container
      else match node.props.get? CoreOptions.JSON_EDGE_COORDS with
        | some .container => .container
        | some .parent => .parent
        | some .root => .root
        | _ => .container
    (node.x + fl0p0, node.y + fl0p0, sm, em, node.x, node.y)

/-- Direct `overlayLayoutNode` threading `(st, ov)` without per-node `IO.Ref` transactions. -/
private def overlayNodeDirect (g : ElkGraph) (n : NodeId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) := do
  let path := pathGet st.nodePath n.idx
  match path with
  | .missing => throwJsonImport "Node did not exist in input."
  | _ =>
    let node := g.node n
    let (gx, gy, sm, em, ax, ay) := computeNodeCoords st.tables node
    if node.ports.isEmpty then
      return (stateSetShape st n.idx gx gy sm em, ov.setShape n.idx ax ay node.width node.height)
    else
      overlayNodeWithPorts g n node path gx gy ax ay sm em st ov

/-- Direct `overlayLayoutPort` threading `(st, ov)` without per-port `IO.Ref` transactions. -/
private def overlayPortDirect (g : ElkGraph) (p : PortId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) := do
  if !pathExists st.portPath p.idx then throwJsonImport "Port did not exist in input."
  let port := g.port p
  let i := st.tables.portBase + p.idx
  let (gx, gy, sm, em, ax, ay) : Float × Float × ShapeCoords × EdgeCoords × Float × Float :=
    match port.parent with
    | some pn =>
      let t := st.tables
      let px := t.globalX.get! pn.idx
      let py := t.globalY.get! pn.idx
      let psm := t.shapeCoords.getD pn.idx .parent
      let pem := t.edgeCoords.getD pn.idx .container
      let sm : ShapeCoords :=
        if port.props.isEmpty then psm
        else match port.props.get? CoreOptions.JSON_SHAPE_COORDS with
          | some .parent => .parent
          | some .root => .root
          | _ => psm
      let em : EdgeCoords :=
        if port.props.isEmpty then pem
        else match port.props.get? CoreOptions.JSON_EDGE_COORDS with
          | some .container => .container
          | some .parent => .parent
          | some .root => .root
          | _ => pem
      let gx := port.x + px
      let gy := port.y + py
      if psm == .root then (gx, gy, sm, em, gx, gy)
      else (gx, gy, sm, em, port.x, port.y)
    | none =>
      let sm : ShapeCoords :=
        if port.props.isEmpty then .parent
        else match port.props.get? CoreOptions.JSON_SHAPE_COORDS with
          | some .parent => .parent
          | some .root => .root
          | _ => .parent
      let em : EdgeCoords :=
        if port.props.isEmpty then .container
        else match port.props.get? CoreOptions.JSON_EDGE_COORDS with
          | some .container => .container
          | some .parent => .parent
          | some .root => .root
          | _ => .container
      (port.x, port.y, sm, em, port.x, port.y)
  let mut st := stateSetShape st i gx gy sm em
  let mut ov := ov.setShape i ax ay port.width port.height
  if let some parentNode := port.parent then
    if !st.insideSelfLoopNodeXDelta.isEmpty || !st.compactedVerticalNodeYDelta.isEmpty then
      let dx? := st.insideSelfLoopNodeXDelta.get? parentNode
      let dy? := st.compactedVerticalNodeYDelta.get? parentNode
      if dx?.isSome || dy?.isSome then
        let side := port.props.getD CoreOptions.PORT_SIDE .undefined
        if let some delta := dx? then
          if side == PortSide.east then
            let x := ov.sx.get! i
            ov := ov.setX i (x - delta)
            st := { st with shiftedEastPortXDelta := st.shiftedEastPortXDelta.insert p delta }
        if let some delta := dy? then
          if side == PortSide.south then
            let y := ov.sy.get! i
            ov := ov.setY i (y - delta)
            st := { st with shiftedSouthPortYDelta := st.shiftedSouthPortYDelta.insert p delta }
  return (st, ov)

/-- Direct `overlayLayoutLabel` threading `(st, ov)` without per-label `IO.Ref` transactions. -/
private def overlayLabelDirect (g : ElkGraph) (l : LabelId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) := do
  if !pathExists st.labelPath l.idx then throwJsonImport "Label did not exist in input."
  let label := g.label l
  let parent := label.parent
  let i := st.tables.labelBase + l.idx
  let t := st.tables
  let ancestor : Option ElementId := match parent with
    | some (.edge e) => (tableGet? st.edgeOriginalParent e.idx).map ElementId.node
    | other => other
  let dx := match ancestor with | some a => tableGX t a | none => fl0p0
  let dy := match ancestor with | some a => tableGY t a | none => fl0p0
  let sm := resolveShapeMode t label.props parent
  let em := resolveEdgeMode t label.props parent
  let gx := label.x + dx
  let gy := label.y + dy
  let (ax, ay) ← match parent with
    | some (.edge e) =>
      let adj := edgeAdjustOf st g e
      if adj.err != 0 then adj.throwErrM
      else pure (adj.adjXPure label.x, adj.adjYPure label.y)
    | some p =>
      let root := match t.shapeCoords.getD (t.index p) .parent with | .root => true | _ => false
      if root then pure (label.x + tableGX t p, label.y + tableGY t p)
      else pure (label.x, label.y)
    | none => pure (label.x, label.y)
  return (stateSetShape st i gx gy sm em, ov.setShape i ax ay label.width label.height)

/-- Tail-recursive `USize` loop overlaying `ports[i:]`. -/
private partial def overlayPortsLoop (g : ElkGraph) (ports : Array PortId) (sz : USize) (hsz : sz = ports.usize)
    (i : USize) (st : ImporterState) (ov : Overlay) : IO (ImporterState × Overlay) := do
  if h : i < sz then
    let p := ports.uget i (Value.lt_size_of_lt_usize_arr ports i (hsz ▸ h))
    let (st, ov) ← overlayPortDirect g p st ov
    overlayPortsLoop g ports sz hsz (i + 1) st ov
  else return (st, ov)

/-- Tail-recursive `USize` loop overlaying `labels[i:]`. -/
private partial def overlayLabelsLoop (g : ElkGraph) (labels : Array LabelId) (sz : USize) (hsz : sz = labels.usize)
    (i : USize) (st : ImporterState) (ov : Overlay) : IO (ImporterState × Overlay) := do
  if h : i < sz then
    let l := labels.uget i (Value.lt_size_of_lt_usize_arr labels i (hsz ▸ h))
    let (st, ov) ← overlayLabelDirect g l st ov
    overlayLabelsLoop g labels sz hsz (i + 1) st ov
  else return (st, ov)

/-- Tail-recursive `USize` loop overlaying all port labels of `ports[i:]`. -/
private partial def overlayPortLabelsLoop (g : ElkGraph) (ports : Array PortId) (sz : USize) (hsz : sz = ports.usize)
    (i : USize) (st : ImporterState) (ov : Overlay) : IO (ImporterState × Overlay) := do
  if h : i < sz then
    let p := ports.uget i (Value.lt_size_of_lt_usize_arr ports i (hsz ▸ h))
    let plabels := (g.port p).labels
    if plabels.isEmpty then overlayPortLabelsLoop g ports sz hsz (i + 1) st ov
    else
      let (st, ov) ← overlayLabelsLoop g plabels plabels.usize rfl 0 st ov
      overlayPortLabelsLoop g ports sz hsz (i + 1) st ov
  else return (st, ov)

/-- Direct `overlayLayoutEdge` threading `(st, ov)`: pure unboxed `EdgeAdjust`, fast 1-section path,
skips port-shift checks when no ports were shifted, and sets `EdgeOut.hasBase`. -/
private def overlayEdgeDirect (g : ElkGraph) (e : EdgeId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) := do
  let path := pathGet st.edgePath e.idx
  match path with
  | .missing => throwJsonImport "Edge did not exist in input."
  | _ =>
    let edge := g.edge e
    let origParent := tableGet? st.edgeOriginalParent e.idx
    let parent := origParent.map ElementId.node
    let t := st.tables
    let sm := resolveShapeMode t edge.props parent
    let em := resolveEdgeMode t edge.props parent
    let di := t.edgeBase + e.idx
    let st := stateSetModes st di sm em
    let adj := edgeAdjustOf st g e
    let edgeId := match tableGet? st.edgeIds e.idx with | some id => id.asString | none => ""
    let hasPortShifts := !st.shiftedEastPortXDelta.isEmpty || !st.shiftedSouthPortYDelta.isEmpty
    let isSelfLoop :=
      if !hasPortShifts then false
      else match edge.sources[0]?, edge.targets[0]? with
        | some s, some tn => ElkGraphUtil.connectableShapeToNode g s == ElkGraphUtil.connectableShapeToNode g tn
        | _, _ => false
    let identity := adj.kind == 0 && !adj.selfLoop
    let secs := edge.sections
    let secsLen := secs.size
    if secsLen > 0 && adj.err != 0 then
      (adj.throwErrM : IO Unit)
    let (sections, hasBase, bad) : Array SectionOut × Bool × Bool :=
      if h1 : secsLen == 1 then
        let sec := secs[0]'(by simp at h1; omega)
        let (so, hb, b) := buildSectionOut g st path adj identity hasPortShifts isSelfLoop sec 0
        (#[so], hb, b)
      else if secsLen == 0 then (#[], false, false)
      else buildSectionsLoop g st path adj identity hasPortShifts isSelfLoop secs secs.usize rfl 0 false false
        (Array.emptyWithCapacity secsLen)
    let containerId : Option String := match origParent with
      | some orig =>
        if st.tables.edgeCoords.getD orig.idx .container == .container then
          edge.containingNode.bind fun c => (g.node c).identifier
        else none
      | none => none
    let junction : Option FloatArray ←
      if edge.props.isEmpty then pure none
      else if edge.props.has CoreOptions.JUNCTION_POINTS then
        match edge.props.get CoreOptions.JUNCTION_POINTS with
        | some jps =>
          if jps.isEmpty then pure none
          else if adj.err != 0 then adj.throwErrM
          else
            let arr := copyBendsLoop jps jps.usize rfl 0 adj identity (.emptyWithCapacity (2 * jps.size))
            pure (some arr)
        | none => pure none
      else pure none
    let ov := if bad then ov.markBad else ov
    let ov := ov.setEdge e.idx { edgeId, sections, junction, container := containerId, hasBase }
    return (st, ov)

/-- Tail-recursive `USize` loop over `containedEdges[i:]` (inline edge transfer without per-edge `IO`
result or tuple allocations on the common label-free edge path). -/
private partial def overlayContainedEdgesLoop (g : ElkGraph) (edges : Array EdgeId) (sz : USize)
    (hsz : sz = edges.usize) (i : USize) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) := do
  if h : i < sz then
    let e := edges.uget i (Value.lt_size_of_lt_usize_arr edges i (hsz ▸ h))
    let path := pathGet st.edgePath e.idx
    match path with
    | .missing => throwJsonImport "Edge did not exist in input."
    | _ =>
      let edge := g.edge e
      let origParent := tableGet? st.edgeOriginalParent e.idx
      let parent := origParent.map ElementId.node
      let t := st.tables
      let sm := resolveShapeMode t edge.props parent
      let em := resolveEdgeMode t edge.props parent
      let di := t.edgeBase + e.idx
      let st := stateSetModes st di sm em
      let adj := edgeAdjustOf st g e
      let edgeId := match tableGet? st.edgeIds e.idx with | some id => id.asString | none => ""
      let hasPortShifts := !st.shiftedEastPortXDelta.isEmpty || !st.shiftedSouthPortYDelta.isEmpty
      let isSelfLoop :=
        if !hasPortShifts then false
        else match edge.sources[0]?, edge.targets[0]? with
          | some s, some tn => ElkGraphUtil.connectableShapeToNode g s == ElkGraphUtil.connectableShapeToNode g tn
          | _, _ => false
      let identity := adj.kind == 0 && !adj.selfLoop
      let secs := edge.sections
      let secsLen := secs.size
      if secsLen > 0 && adj.err != 0 then
        (adj.throwErrM : IO Unit)
      let (sections, hasBase, bad) : Array SectionOut × Bool × Bool :=
        if h1 : secsLen == 1 then
          let sec := secs[0]'(by simp at h1; omega)
          let (so, hb, b) := buildSectionOut g st path adj identity hasPortShifts isSelfLoop sec 0
          (#[so], hb, b)
        else if secsLen == 0 then (#[], false, false)
        else buildSectionsLoop g st path adj identity hasPortShifts isSelfLoop secs secs.usize rfl 0 false false
          (Array.emptyWithCapacity secsLen)
      let containerId : Option String := match origParent with
        | some orig =>
          if st.tables.edgeCoords.getD orig.idx .container == .container then
            edge.containingNode.bind fun c => (g.node c).identifier
          else none
        | none => none
      let junction : Option FloatArray ←
        if edge.props.isEmpty then pure none
        else if edge.props.has CoreOptions.JUNCTION_POINTS then
          match edge.props.get CoreOptions.JUNCTION_POINTS with
          | some jps =>
            if jps.isEmpty then pure none
            else if adj.err != 0 then adj.throwErrM
            else
              let arr := copyBendsLoop jps jps.usize rfl 0 adj identity (.emptyWithCapacity (2 * jps.size))
              pure (some arr)
          | none => pure none
        else pure none
      let ov := if bad then ov.markBad else ov
      let ov := ov.setEdge e.idx { edgeId, sections, junction, container := containerId, hasBase }
      let elabels := edge.labels
      if elabels.isEmpty then
        overlayContainedEdgesLoop g edges sz hsz (i + 1) st ov
      else
        let (st, ov) ← overlayLabelsLoop g elabels elabels.usize rfl 0 st ov
        overlayContainedEdgesLoop g edges sz hsz (i + 1) st ov
  else return (st, ov)

/-- Tail-recursive DFS loop for `overlayNodesAndPorts` (zero `while`/tuple/per-node `IO` allocs on
portless nodes). -/
private partial def overlayNodesLoop (g : ElkGraph) (st : ImporterState) (ov : Overlay)
    (stack : Array NodeId) : IO (ImporterState × Overlay) := do
  if stack.isEmpty then return (st, ov)
  let n := stack.back!
  let stack := stack.pop
  let path := pathGet st.nodePath n.idx
  match path with
  | .missing => throwJsonImport "Node did not exist in input."
  | _ =>
    let node := g.node n
    let (gx, gy, sm, em, ax, ay) := computeNodeCoords st.tables node
    let stack := if node.children.isEmpty then stack
      else pushAllNodesU node.children node.children.usize rfl 0 stack
    if node.ports.isEmpty then
      let st := stateSetShape st n.idx gx gy sm em
      let ov := ov.setShape n.idx ax ay node.width node.height
      overlayNodesLoop g st ov stack
    else
      let (st, ov) ← overlayNodeWithPorts g n node path gx gy ax ay sm em st ov
      let (st, ov) ← overlayPortsLoop g node.ports node.ports.usize rfl 0 st ov
      overlayNodesLoop g st ov stack

/-- Tail-recursive DFS loop for `overlayEdgesAndLabels` (zero `while`/tuple allocs). -/
private partial def overlayEdgesAndLabelsLoop (g : ElkGraph) (st : ImporterState) (ov : Overlay)
    (stack : Array NodeId) : IO (ImporterState × Overlay) := do
  if stack.isEmpty then return (st, ov)
  let n := stack.back!
  let stack := stack.pop
  let node := g.node n
  let stack := if node.children.isEmpty then stack
    else pushAllNodesU node.children node.children.usize rfl 0 stack
  if node.labels.isEmpty && node.ports.isEmpty && node.containedEdges.isEmpty then
    overlayEdgesAndLabelsLoop g st ov stack
  else
    let (st, ov) ← if node.labels.isEmpty then pure (st, ov)
      else overlayLabelsLoop g node.labels node.labels.usize rfl 0 st ov
    let (st, ov) ← if node.ports.isEmpty then pure (st, ov)
      else overlayPortLabelsLoop g node.ports node.ports.usize rfl 0 st ov
    let (st, ov) ← if node.containedEdges.isEmpty then pure (st, ov)
      else overlayContainedEdgesLoop g node.containedEdges node.containedEdges.usize rfl 0 st ov
    overlayEdgesAndLabelsLoop g st ov stack

/-- `overlayNodesAndPorts` directly over `(st, ov)` with an explicit DFS stack. -/
private def overlayNodesAndPortsDirect (g : ElkGraph) (root : NodeId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) :=
  overlayNodesLoop g st ov ((Array.emptyWithCapacity 64).push root)

/-- `overlayEdgesAndLabels` directly over `(st, ov)` with an explicit DFS stack. -/
private def overlayEdgesAndLabelsDirect (g : ElkGraph) (root : NodeId) (st : ImporterState) (ov : Overlay) :
    IO (ImporterState × Overlay) :=
  if g.edges.isEmpty && g.labels.isEmpty then pure (st, ov)
  else overlayEdgesAndLabelsLoop g st ov ((Array.emptyWithCapacity 64).push root)

/-- Runs a direct `(st, ov)` step inside `OverlayM`, keeping both states uniquely owned. -/
@[inline] private def liftDirect (f : ElkGraph → ImporterState → Overlay → IO (ImporterState × Overlay)) :
    OverlayM Unit := do
  let g ← getG
  let st ← modifyGetThe ImporterState fun s => (s, {})
  let ov ← modifyGetThe Overlay fun o => (o, Inhabited.default)
  let (st', ov') ← f g st ov
  modifyThe ImporterState fun _ => st'
  modifyThe Overlay fun _ => ov'

/-- `transferLayoutNode` into the overlay. -/
def overlayLayoutNode (n : NodeId) : OverlayM Unit := liftDirect fun g st ov => overlayNodeDirect g n st ov

/-- `transferLayoutPort` into the overlay. -/
def overlayLayoutPort (p : PortId) : OverlayM Unit := liftDirect fun g st ov => overlayPortDirect g p st ov

/-- `transferLayoutEdge` into the overlay. -/
def overlayLayoutEdge (e : EdgeId) : OverlayM Unit := liftDirect fun g st ov => overlayEdgeDirect g e st ov

/-- `transferLayoutLabel` into the overlay. -/
def overlayLayoutLabel (l : LabelId) : OverlayM Unit := liftDirect fun g st ov => overlayLabelDirect g l st ov

/-- `transferNodesAndPorts` into the overlay. -/
def overlayNodesAndPorts (root : NodeId) : OverlayM Unit :=
  liftDirect fun g st ov => overlayNodesAndPortsDirect g root st ov

/-- `transferEdgesAndLabels` into the overlay. -/
def overlayEdgesAndLabels (root : NodeId) : OverlayM Unit :=
  liftDirect fun g st ov => overlayEdgesAndLabelsDirect g root st ov

/-- `transferLayout` into an overlay (the document is not changed). Same errors, in the same order,
and the same importer state (coordinate tables, compaction records) as `transferLayout` before its
parent size corrections; `Overlay.ok` is false when the overlay does not reproduce it. -/
def transferLayoutOverlay : ImportM Overlay := do
  -- Take exclusive ownership of `ImporterState` so `tables` and compaction maps mutate in place.
  let st ← modifyGetThe ImporterState fun s => (s, {})
  let some root := st.rootNode | do
    modifyThe ImporterState fun _ => st
    throwJsonImport "No input model available."
  let hint := Id.run do
    let opts := match JsonAdapter.optObject st.model Key.layoutOptions with
      | some o => some o
      | none => JsonAdapter.optObject st.model Key.properties
    let v := opts.bind fun o => match o.get? "org.eclipse.elk.hierarchyHandling" with
      | some v => some v
      | none => o.get? "hierarchyHandling"
    return ((v.bind (·.getStr?)).map fun s => s.toUpper == "INCLUDE_CHILDREN").getD false
  let g ← getG
  let tables := TransferTables.create g.nodes.size g.ports.size g.labels.size g.edges.size
  let ov := Overlay.create tables.edgeBase g.edges.size
  let ov := if st.index.regular then ov else ov.markBad
  let st := { st with rootIncludeChildrenHint := hint, tables }
  let (st, ov) ← overlayNodesAndPortsDirect g root st ov
  let (st, ov) ← overlayEdgesAndLabelsDirect g root st ov
  -- `fixParentWidthsForCompactedPassthroughNodes` / `fixParentHeightsForCompactedVerticalNodes`
  let fixes := (!st.passthroughCompactedParentKeys.isEmpty || !st.verticalCompactedParentKeys.isEmpty)
    && !st.rootIncludeChildrenHint
  modifyThe ImporterState fun _ => st
  return if fixes then ov.markBad else ov

end JsonImporter

/-! ## The document with the overlay applied -/

namespace Overlay

/-- The placement and dense-index data the overlay is applied with. -/
structure Ctx where
  ix : ElemIndex
  ov : Overlay
  portBase : Nat
  labelBase : Nat

/-- The context of an importer state and its overlay. -/
def Ctx.ofState (st : ImporterState) (ov : Overlay) : Ctx :=
  { ix := st.index, ov, portBase := st.tables.portBase, labelBase := st.tables.labelBase }

/-- `{"x": x, "y": y}` (`pointObject` of the transfer). -/
def pointValue (x y : Float) : Value := .obj #[(Key.x, .ofFloatElk x), (Key.y, .ofFloatElk y)]

/-- Points `x₀, y₀, x₁, y₁, …` as an array of `pointValue`s. -/
def pointsValue (xs : FloatArray) : Value := Id.run do
  let mut out : Array Value := Array.emptyWithCapacity (xs.size / 2)
  let mut i := 0
  while i + 1 < xs.size do
    out := out.push (pointValue (xs.get! i) (xs.get! (i + 1)))
    i := i + 2
  return .arr out

/-- The section object of `transfer_layout_edge` (`input`: the edge's first `sections` member). -/
def sectionValue (edgeId : String) (input : Option Value) (so : SectionOut) : Value :=
  let base : Value := match so.base with
    | some j =>
      match input with
      | some (.arr xs) =>
        match xs[j]? with
        | some v@(.obj _) => v
        | _ => .obj #[]
      | _ => .obj #[]
    | none => .obj #[(Key.id, .str (so.fallbackId edgeId))]
  let obj := base.set Key.startPoint (pointValue so.sx so.sy)
  let obj := obj.set Key.endPoint (pointValue so.ex so.ey)
  let obj := if so.bends.size == 0 then obj else obj.set Key.bendPoints (pointsValue so.bends)
  let obj := match so.inShape with
    | some id => obj.set Key.incomingShape id.toValue
    | none => obj
  let obj := match so.outShape with
    | some id => obj.set Key.outgoingShape id.toValue
    | none => obj
  let obj := match so.inSecs with
    | some ids => obj.set Key.incomingSections (.arr (ids.map JsonId.toValue))
    | none => obj
  match so.outSecs with
  | some ids => obj.set Key.outgoingSections (.arr (ids.map JsonId.toValue))
  | none => obj

/-- `transferXywh` of shape `i` on an object's members. -/
@[inline] def applyXywh (ov : Overlay) (i : Nat) (kvs : Array (String × Value)) : Array (String × Value) :=
  if ov.isDone i then
    Value.setEntry (Value.setEntry (Value.setEntry (Value.setEntry kvs Key.x (.ofFloatElk (ov.sx.get! i)))
      Key.y (.ofFloatElk (ov.sy.get! i))) Key.width (.ofFloatElk (ov.sw.get! i))) Key.height (.ofFloatElk (ov.sh.get! i))
  else kvs

/-- `f` applied to the elements of the first member named `key` when it is an array (the array the
importer read). -/
@[inline] def modifyArrayMember (kvs : Array (String × Value)) (key : String) (f : Array Value → Array Value) :
    Array (String × Value) :=
  let j := Value.keyIndex kvs key
  if j < kvs.size then
    kvs.modifyIn j fun kv => match kv with
      | (k, .arr xs) => (k, .arr (f xs))
      | kv => kv
  else kvs

/-- `f id` on the objects of `xs` from `i` on, where the objects get consecutive ids from `id`. -/
@[specialize] partial def mapConsecutive (f : Nat → Value → Value) (xs : Array Value) (i id : Nat) : Array Value :=
  if h : i < xs.size then
    if xs[i].isObj then mapConsecutive f (xs.modifyIn i (f id)) (i + 1) (id + 1)
    else mapConsecutive f xs (i + 1) id
  else xs

/-- A label object with the overlay applied. -/
def matLabel (c : Ctx) (l : Nat) (v : Value) : Value :=
  match v with
  | .obj kvs => .obj (applyXywh c.ov (c.labelBase + l) kvs)
  | other => other

/-- A port object with the overlay applied. -/
def matPort (c : Ctx) (p : Nat) (v : Value) : Value :=
  match v with
  | .obj kvs =>
    let kvs := modifyArrayMember kvs Key.labels (mapConsecutive (matLabel c) · 0 (c.ix.portFirstLabel.getD p 0))
    .obj (applyXywh c.ov (c.portBase + p) kvs)
  | other => other

/-- An edge object with the overlay applied (`transfer_layout_edge`'s writes in their order). -/
def matEdge (c : Ctx) (e : Nat) (v : Value) : Value :=
  match v with
  | .obj kvs =>
    let kvs := modifyArrayMember kvs Key.labels (mapConsecutive (matLabel c) · 0 (c.ix.edgeFirstLabel.getD e 0))
    match c.ov.edges.getD e none with
    | none => .obj kvs
    | some eo =>
      let o : Value := .obj kvs
      let o := if eo.sections.isEmpty then o
        else
          let input := if eo.hasBase then Value.lookup kvs Key.sections else none
          (o.remove Key.sections).set Key.sections (.arr (eo.sections.map (sectionValue eo.edgeId input)))
      let o := match eo.junction with
        | some j => o.set Key.junctionPoints (pointsValue j)
        | none => o
      match eo.container with
      | some cid => o.set Key.container (.str cid)
      | none => o
  | other => other

mutual

/-- A node object (node id `n`) and everything below it with the overlay applied. -/
partial def matNode (c : Ctx) (n : Nat) (v : Value) : Value :=
  match v with
  | .obj kvs =>
    let kvs := modifyArrayMember kvs Key.ports (mapConsecutive (matPort c) · 0 (c.ix.nodeFirstPort.getD n 0))
    let kvs := modifyArrayMember kvs Key.labels (mapConsecutive (matLabel c) · 0 (c.ix.nodeFirstLabel.getD n 0))
    let kvs := modifyArrayMember kvs Key.children (matChildren c · 0 (n + 1))
    let kvs := modifyArrayMember kvs Key.edges (mapConsecutive (matEdge c) · 0 (c.ix.nodeFirstEdge.getD n 0))
    .obj (applyXywh c.ov n kvs)
  | other => other

/-- The objects of a `children` array from `i` on, the next one being node `id` (preorder ids). -/
partial def matChildren (c : Ctx) (xs : Array Value) (i id : Nat) : Array Value :=
  if i < xs.size then
    if (xs.getD i .null).isObj then
      matChildren c (xs.modifyIn i (matNode c id)) (i + 1) (c.ix.nodeSubtreeEnd.getD id (id + 1))
    else matChildren c xs (i + 1) id
  else xs

end

/-- The document `transferLayout` would have written (the root object is node `0`). -/
def materialize (c : Ctx) (model : Value) : Value := matNode c 0 model

end Overlay

end Elk.Json
