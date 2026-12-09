import Elk.Core.Util.Adapters.GraphAdapters
import Elk.Graph.Monad
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.common.nodespacing.NodeMarginCalculator`

Calculates node margins from the bounding box of the node, its labels, its ports, its port
labels and the head/tail labels of incident edges (elk-rs `nodespacing::node_margin_calculator`).
Java puts the class directly into `nodespacing`; the `Calculators` directory is only a file
grouping.

The Java/elk-rs calculator stores the `GraphAdapter` it was created for and offers a fluent
`exclude…()` builder; here the calculator is a plain record of the four flags and the adapters
and the graph are passed to `process` / `processNode`. Margins are written with
`NodeAdapter.setMargin`. The label spacing is the graph's `SPACING_LABEL_NODE`.

`processElkGraph` (ORM) is the same calculation for an `ElkGraph` with the `ElkGraphAdapters`, read
from the arena by pure functions (`nodeMarginOf`) instead of one monadic adapter call per value:
the generic version spent most of its time in closure calls, `KVector` results and the edge arrays
of `allIncomingEdges`/`allOutgoingEdges`. Every read is an adapter read without side effects, and the
only write is the margin of each node in the same order, so the result is the same; a differential
test compares both on random graphs (`alg.common.nodespacing.marginFastPath`).
-/

namespace Elk.Alg.Common.NodeSpacing

open Elk Elk.Graph Elk.Core.Math Elk.Core.Util Elk.Core.Options Elk.Core.Util.Adapters

/-- `NodeMarginCalculator`: which elements contribute to the node margins (all by default). -/
structure NodeMarginCalculator where
  /-- `includeLabels`: node labels. -/
  includeLabels : Bool := true
  /-- `includePorts`: ports. -/
  includePorts : Bool := true
  /-- `includePortLabels`: port labels. -/
  includePortLabels : Bool := true
  /-- `includeEdgeHeadTailLabels`: head labels of incoming and tail labels of outgoing edges. -/
  includeEdgeHeadTailLabels : Bool := true
  deriving Inhabited, Repr, BEq

namespace NodeMarginCalculator

/-- `new NodeMarginCalculator(adapter)` (elk-rs `NodeMarginCalculator::new`): everything included. -/
def new : NodeMarginCalculator := {}

/-- `excludeLabels()`: do not consider node labels. -/
def excludeLabels (c : NodeMarginCalculator) : NodeMarginCalculator := { c with includeLabels := false }

/-- `excludePorts()`: do not consider ports. -/
def excludePorts (c : NodeMarginCalculator) : NodeMarginCalculator := { c with includePorts := false }

/-- `excludePortLabels()`: do not consider port labels. -/
def excludePortLabels (c : NodeMarginCalculator) : NodeMarginCalculator := { c with includePortLabels := false }

/-- `excludeEdgeHeadTailLabels()`: do not consider the head and tail labels of edges. -/
def excludeEdgeHeadTailLabels (c : NodeMarginCalculator) : NodeMarginCalculator :=
  { c with includeEdgeHeadTailLabels := false }

variable {m : Type → Type} [Monad m] {G N P L E : Type}

/-- `computeLabelBox(labelBox, label, incomingEdge, node, port, portLabelSpace, labelSpacing)`
(elk-rs `compute_label_box`): a rough estimate of an edge end label's box. Without a port the box
is left of the node (incoming) or right of it (outgoing), at the node's top. With a port it starts
at the port and is moved past the port and its labels (`portLabelSpace`) on the port's side
(UNDEFINED like EAST); NORTH/SOUTH boxes also move right of the port. -/
def computeLabelBox (a : GraphAdapters m G N P L E) (label : L) (incomingEdge : Bool) (node : N)
    (port : Option P) (portLabelSpace : Option KVector) (labelSpacing : Float) : m ElkRectangle := do
  let nodePos ← a.node.getPosition node
  let mut x := nodePos.x
  let mut y := nodePos.y
  if let some p := port then
    let portPos ← a.port.getPosition p
    x := x + portPos.x
    y := y + portPos.y
  let labelSize ← a.label.getSize label
  let width := labelSize.x
  let height := labelSize.y
  match port with
  | none =>
    if incomingEdge then
      x := x - (labelSpacing + labelSize.x)
    else
      x := x + ((← a.node.getSize node).x + labelSpacing)
    return { x, y, width, height }
  | some p =>
    let portSize ← a.port.getSize p
    let portLabelSpace := portLabelSpace.getD KVector.zero
    match ← a.portSide p with
    | .undefined | .east =>
      x := x + (portSize.x + labelSpacing + portLabelSpace.x + labelSpacing)
    | .west =>
      x := x - (labelSpacing + portLabelSpace.x + labelSpacing + labelSize.x)
    | .north =>
      x := x + (portSize.x + labelSpacing)
      y := y - (labelSpacing + portLabelSpace.y + labelSpacing + labelSize.y)
    | .south =>
      x := x + (portSize.x + labelSpacing)
      y := y + (portSize.y + labelSpacing + portLabelSpace.y + labelSpacing)
    return { x, y, width, height }

/-- `processEdgeHeadTailLabels(boundingBox, outgoingEdges, incomingEdges, node, port,
portLabelSpace, labelSpacing)` (elk-rs `process_edge_head_tail_labels`): adds the boxes of the
`TAIL` labels of the outgoing edges and of the `HEAD` labels of the incoming edges (placement
default `CENTER`) to the bounding box. -/
def processEdgeHeadTailLabels (a : GraphAdapters m G N P L E) (boundingBox : ElkRectangle)
    (outgoingEdges incomingEdges : Array E) (node : N) (port : Option P) (portLabelSpace : Option KVector)
    (labelSpacing : Float) : m ElkRectangle := do
  let mut boundingBox := boundingBox
  for edge in outgoingEdges do
    for label in ← a.edgeLabels edge do
      let placement ← a.label.getPropertyD label CoreOptions.EDGE_LABELS_PLACEMENT EdgeLabelPlacement.center
      if placement == .tail then
        let labelBox ← computeLabelBox a label false node port portLabelSpace labelSpacing
        boundingBox := boundingBox.union labelBox
  for edge in incomingEdges do
    for label in ← a.edgeLabels edge do
      let placement ← a.label.getPropertyD label CoreOptions.EDGE_LABELS_PLACEMENT EdgeLabelPlacement.center
      if placement == .head then
        let labelBox ← computeLabelBox a label true node port portLabelSpace labelSpacing
        boundingBox := boundingBox.union labelBox
  return boundingBox

/-- The space the port's labels need next to the port for the edge end label estimate (elk-rs
inline block of `process_node_with_spacing`): `(-spacing, -spacing)` plus each label's size and
spacing if the node's port labels are placed `OUTSIDE`, clamped at `0`. -/
def requiredPortLabelSpace (a : GraphAdapters m G N P L E) (node : N) (port : P) (labelSpacing : Float) :
    m KVector := do
  let mut space : KVector := ⟨-labelSpacing, -labelSpacing⟩
  let placement ← a.node.getProperty node CoreOptions.PORT_LABELS_PLACEMENT
  if (placement.map (·.contains .outside)).getD false then
    for label in ← a.portLabels port do
      let labelSize ← a.label.getSize label
      space := ⟨space.x + (labelSize.x + labelSpacing), space.y + (labelSize.y + labelSpacing)⟩
  return ⟨javaMax space.x 0.0, javaMax space.y 0.0⟩

/-- Adds one port's box, its labels' boxes and its edge end label boxes to the bounding box (the
`for port in node.get_ports()` body of elk-rs `process_node_with_spacing`). -/
private def addPortBoxes (c : NodeMarginCalculator) (a : GraphAdapters m G N P L E) (node : N) (nodePos : KVector)
    (port : P) (labelSpacing : Float) (boundingBox : ElkRectangle) : m ElkRectangle := do
  let mut boundingBox := boundingBox
  let portPos ← a.port.getPosition port
  let portSize ← a.port.getSize port
  let portX := portPos.x + nodePos.x
  let portY := portPos.y + nodePos.y
  if c.includePorts then
    boundingBox := boundingBox.union { x := portX, y := portY, width := portSize.x, height := portSize.y }
  if c.includePortLabels then
    for label in ← a.portLabels port do
      let labelPos ← a.label.getPosition label
      let labelSize ← a.label.getSize label
      boundingBox := boundingBox.union
        { x := labelPos.x + portX, y := labelPos.y + portY, width := labelSize.x, height := labelSize.y }
  if c.includeEdgeHeadTailLabels then
    let requiredSpace ← requiredPortLabelSpace a node port labelSpacing
    boundingBox ← processEdgeHeadTailLabels a boundingBox (← a.portOutgoingEdges port)
      (← a.portIncomingEdges port) node (some port) (some requiredSpace) labelSpacing
  return boundingBox

/-- `processNode(node, labelSpacing)` (elk-rs `process_node_with_spacing`): the union of the node
bounds with the included elements (node labels, ports, port labels, edge end labels at ports and at
the node) gives the margin on each side (at least `0`), written with `NodeAdapter.setMargin`. -/
def processNodeWithSpacing (c : NodeMarginCalculator) (a : GraphAdapters m G N P L E) (node : N)
    (labelSpacing : Float) : m Unit := do
  let nodePos ← a.node.getPosition node
  let nodeSize ← a.node.getSize node
  let mut boundingBox := ElkRectangle.ofValues nodePos.x nodePos.y nodeSize.x nodeSize.y
  if c.includeLabels then
    for label in ← a.nodeLabels node do
      let labelPos ← a.label.getPosition label
      let labelSize ← a.label.getSize label
      boundingBox := boundingBox.union
        { x := labelPos.x + nodePos.x, y := labelPos.y + nodePos.y, width := labelSize.x, height := labelSize.y }
  for port in ← a.nodePorts node do
    boundingBox ← addPortBoxes c a node nodePos port labelSpacing boundingBox
  if c.includeEdgeHeadTailLabels then
    boundingBox ← processEdgeHeadTailLabels a boundingBox (← a.nodeOutgoingEdges node)
      (← a.nodeIncomingEdges node) node none none labelSpacing
  -- every field of the node's margin is replaced (`NodeAdapter.getMargin()` need not be read)
  let margin : ElkMargin := {
    top := javaMax 0.0 (nodePos.y - boundingBox.y)
    bottom := javaMax 0.0 (boundingBox.y + boundingBox.height - (nodePos.y + nodeSize.y))
    left := javaMax 0.0 (nodePos.x - boundingBox.x)
    right := javaMax 0.0 (boundingBox.x + boundingBox.width - (nodePos.x + nodeSize.x)) }
  a.setNodeMargin node margin

/-- `process()`: calculates and assigns margins to all nodes of the graph (label spacing: the
graph's `SPACING_LABEL_NODE`). -/
def process (c : NodeMarginCalculator) (a : GraphAdapters m G N P L E) (graph : G) : m Unit := do
  let spacing ← a.graph.getPropertyD graph CoreOptions.SPACING_LABEL_NODE 0.0
  for node in ← a.getNodes graph do
    processNodeWithSpacing c a node spacing

/-- `processNode(node)`: calculates and assigns margins to the given node, which is expected to be
part of the graph (label spacing: the graph's `SPACING_LABEL_NODE`). -/
def processNode (c : NodeMarginCalculator) (a : GraphAdapters m G N P L E) (graph : G) (node : N) : m Unit := do
  let spacing ← a.graph.getPropertyD graph CoreOptions.SPACING_LABEL_NODE 0.0
  processNodeWithSpacing c a node spacing

/-! ### `ElkGraph` fast path (ORM)

The functions below mirror the generic ones above on an `ElkGraph` read once: the `ElkGraphAdapters`
accessors are `(x, y)`/`(width, height)` of the element, its `labels`/`ports`/edge lists, and
`props.get`/`props.getD` (their default override only concerns `PORT_BORDER_OFFSET`, which is not
read here). The arithmetic is copied term by term (same operations in the same order). -/

/-- `computeLabelBox` on an `ElkGraph` (`port` with its precomputed `portLabelSpace`). -/
def labelBoxOf (g : ElkGraph) (label : LabelId) (incomingEdge : Bool) (nd : ElkNode) (port : Option PortId)
    (portLabelSpace : Option KVector) (labelSpacing : Float) : ElkRectangle :=
  let lb := g.label label
  let width := lb.width
  let height := lb.height
  match port with
  | none =>
    let x := if incomingEdge then nd.x - (labelSpacing + lb.width) else nd.x + (nd.width + labelSpacing)
    { x, y := nd.y, width, height }
  | some p =>
    let pt := g.port p
    let x := nd.x + pt.x
    let y := nd.y + pt.y
    let portLabelSpace := portLabelSpace.getD KVector.zero
    match pt.props.getD CoreOptions.PORT_SIDE PortSide.undefined with
    | .undefined | .east =>
      { x := x + (pt.width + labelSpacing + portLabelSpace.x + labelSpacing), y, width, height }
    | .west =>
      { x := x - (labelSpacing + portLabelSpace.x + labelSpacing + lb.width), y, width, height }
    | .north =>
      { x := x + (pt.width + labelSpacing), y := y - (labelSpacing + portLabelSpace.y + labelSpacing + lb.height),
        width, height }
    | .south =>
      { x := x + (pt.width + labelSpacing), y := y + (pt.height + labelSpacing + portLabelSpace.y + labelSpacing),
        width, height }

/-- The edge end label loop of `processEdgeHeadTailLabels` over the edges `edges[k:]`: the labels with
placement `wanted` (`.tail` for outgoing, `.head` for incoming edges) are added. -/
partial def edgeLabelBoxesFrom (g : ElkGraph) (edges : Array EdgeId) (k : Nat) (wanted : EdgeLabelPlacement)
    (incomingEdge : Bool) (nd : ElkNode) (port : Option PortId) (portLabelSpace : Option KVector) (labelSpacing : Float)
    (boundingBox : ElkRectangle) : ElkRectangle :=
  if h : k < edges.size then
    let boundingBox := (g.edge edges[k]).labels.foldl (init := boundingBox) fun bb label =>
      if (g.label label).props.getD CoreOptions.EDGE_LABELS_PLACEMENT EdgeLabelPlacement.center == wanted then
        bb.union (labelBoxOf g label incomingEdge nd port portLabelSpace labelSpacing)
      else bb
    edgeLabelBoxesFrom g edges (k + 1) wanted incomingEdge nd port portLabelSpace labelSpacing boundingBox
  else boundingBox

/-- `requiredPortLabelSpace` on an `ElkGraph`. -/
def requiredPortLabelSpaceOf (g : ElkGraph) (nd : ElkNode) (pt : ElkPort) (labelSpacing : Float) : KVector :=
  let space : KVector := ⟨-labelSpacing, -labelSpacing⟩
  let space := if ((nd.props.get CoreOptions.PORT_LABELS_PLACEMENT).map (·.contains .outside)).getD false then
      pt.labels.foldl (init := space) fun space label =>
        let lb := g.label label
        ⟨space.x + (lb.width + labelSpacing), space.y + (lb.height + labelSpacing)⟩
    else space
  ⟨javaMax space.x fl0p0, javaMax space.y fl0p0⟩

/-- `addPortBoxes` on an `ElkGraph`. -/
def portBoxesOf (c : NodeMarginCalculator) (g : ElkGraph) (nd : ElkNode) (port : PortId) (labelSpacing : Float)
    (boundingBox : ElkRectangle) : ElkRectangle :=
  let pt := g.port port
  let portX := pt.x + nd.x
  let portY := pt.y + nd.y
  let boundingBox := if c.includePorts then
      boundingBox.union { x := portX, y := portY, width := pt.width, height := pt.height }
    else boundingBox
  let boundingBox := if c.includePortLabels then
      pt.labels.foldl (init := boundingBox) fun bb label =>
        let lb := g.label label
        bb.union { x := lb.x + portX, y := lb.y + portY, width := lb.width, height := lb.height }
    else boundingBox
  if c.includeEdgeHeadTailLabels then
    let requiredSpace := some (requiredPortLabelSpaceOf g nd pt labelSpacing)
    let boundingBox :=
      edgeLabelBoxesFrom g pt.outgoingEdges 0 .tail false nd (some port) requiredSpace labelSpacing boundingBox
    edgeLabelBoxesFrom g pt.incomingEdges 0 .head true nd (some port) requiredSpace labelSpacing boundingBox
  else boundingBox

/-- Shared zero margin for nodes with no contributing labels, ports or edges. -/
private def ZERO_MARGIN : ElkMargin := {}

/-- Shared `PropValue.margins ZERO_MARGIN` (avoids per-node `PropValue` boxing). -/
private def ZERO_MARGIN_VAL : PropValue := .margins ZERO_MARGIN

/-- Shared one-entry `PropertyMap` holding only zero `MARGINS` (for plain nodes with empty props). -/
private def ZERO_MARGIN_PROPS : PropertyMap := { entries := #[(CoreOptions.MARGINS.key, ZERO_MARGIN_VAL)] }

/-- Whether a node has no contributing labels, ports or edges for `c` and a finite position and
size (its margin is guaranteed zero; a non-finite one gives Java's `Math.max(0, NaN)` = `NaN`). -/
@[inline] private def isTrivialMarginNode (c : NodeMarginCalculator) (nd : ElkNode) : Bool :=
  (!c.includeLabels || nd.labels.isEmpty) && nd.ports.isEmpty &&
    (!c.includeEdgeHeadTailLabels || (nd.outgoingEdges.isEmpty && nd.incomingEdges.isEmpty)) &&
    (nd.x + nd.y + nd.width + nd.height).isFinite

/-- `processNodeWithSpacing` on an `ElkGraph`: the margin the generic version writes. The edge loops
over `allOutgoingEdges`/`allIncomingEdges` (the node's edges, then each port's) visit the same
edges in the same order without concatenating the lists. -/
def nodeMarginOf (c : NodeMarginCalculator) (g : ElkGraph) (node : NodeId) (labelSpacing : Float) : ElkMargin :=
  let nd := g.node node
  if isTrivialMarginNode c nd then ZERO_MARGIN
  else
    let boundingBox := ElkRectangle.ofValues nd.x nd.y nd.width nd.height
    let boundingBox := if c.includeLabels && !nd.labels.isEmpty then
        nd.labels.foldl (init := boundingBox) fun bb label =>
          let lb := g.label label
          bb.union { x := lb.x + nd.x, y := lb.y + nd.y, width := lb.width, height := lb.height }
      else boundingBox
    let boundingBox := if !nd.ports.isEmpty then
        nd.ports.foldl (init := boundingBox) fun bb port => portBoxesOf c g nd port labelSpacing bb
      else boundingBox
    let boundingBox := if c.includeEdgeHeadTailLabels then
        let bb := if nd.outgoingEdges.isEmpty then boundingBox
          else edgeLabelBoxesFrom g nd.outgoingEdges 0 .tail false nd none none labelSpacing boundingBox
        let bb := if nd.ports.isEmpty then bb
          else nd.ports.foldl (init := bb) fun bb p =>
            let es := (g.port p).outgoingEdges
            if es.isEmpty then bb else edgeLabelBoxesFrom g es 0 .tail false nd none none labelSpacing bb
        let bb := if nd.incomingEdges.isEmpty then bb
          else edgeLabelBoxesFrom g nd.incomingEdges 0 .head true nd none none labelSpacing bb
        if nd.ports.isEmpty then bb
        else nd.ports.foldl (init := bb) fun bb p =>
          let es := (g.port p).incomingEdges
          if es.isEmpty then bb else edgeLabelBoxesFrom g es 0 .head true nd none none labelSpacing bb
      else boundingBox
    { top := javaMax fl0p0 (nd.y - boundingBox.y)
      bottom := javaMax fl0p0 (boundingBox.y + boundingBox.height - (nd.y + nd.height))
      left := javaMax fl0p0 (nd.x - boundingBox.x)
      right := javaMax fl0p0 (boundingBox.x + boundingBox.width - (nd.x + nd.width)) }

/-- `NodeAdapter.setMargin(margin)` of the `ElkGraphAdapters` (not inlined: the node is updated in place). -/
@[noinline] def setMarginsOf (margin : ElkMargin) (nd : ElkNode) : ElkNode :=
  { nd with props := nd.props.set CoreOptions.MARGINS margin }

/-- Sets zero `MARGINS` on a node using the shared `ZERO_MARGIN_PROPS` when `nd.props` is empty. -/
@[noinline] private def setZeroMarginsOf (nd : ElkNode) : ElkNode :=
  if nd.props.isEmpty then { nd with props := ZERO_MARGIN_PROPS }
  else { nd with props := nd.props.setRaw CoreOptions.MARGINS.key ZERO_MARGIN_VAL }

/-- Sets `MARGINS` on `nodes[idx]` in place (isolated from `ElkGraph` so `nodes` is uniquely owned). -/
@[noinline] private def setMarginsAt (nodes : Array ElkNode) (idx : Nat) (margin : ElkMargin) : Array ElkNode :=
  nodes.modifyIn idx (setMarginsOf margin)

/-- Sets zero `MARGINS` on `nodes[idx]` in place (isolated from `ElkGraph` so `nodes` is uniquely owned). -/
@[noinline] private def setZeroMarginsAt (nodes : Array ElkNode) (idx : Nat) : Array ElkNode :=
  nodes.modifyIn idx setZeroMarginsOf

/-- Resets `g` before mutating `g.nodes` so `g.nodes` stays RC=1 (no array copy). -/
@[noinline] private def writeZeroMargins (g : ElkGraph) (node : NodeId) : ElkGraph :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    ⟨setZeroMarginsAt nodes node.idx, ports, edges, labels, sections⟩

/-- Resets `g` before mutating `g.nodes` so `g.nodes` stays RC=1 (no array copy). -/
@[noinline] private def writeMargins (g : ElkGraph) (node : NodeId) (margin : ElkMargin) : ElkGraph :=
  match g with
  | ⟨nodes, ports, edges, labels, sections⟩ =>
    ⟨setMarginsAt nodes node.idx margin, ports, edges, labels, sections⟩

/-- Single-pass pure update of all children's margins in `g` (`children[i:]`), keeping `g.nodes`
uniquely referenced in place. -/
private partial def processElkGraphLoop (c : NodeMarginCalculator) (children : Array NodeId)
    (spacing : Float) (i : Nat) (g : ElkGraph) : ElkGraph :=
  if h : i < children.size then
    let node := children[i]
    let g :=
      if isTrivialMarginNode c (g.node node) then
        writeZeroMargins g node
      else
        let margin := c.nodeMarginOf g node spacing
        writeMargins g node margin
    processElkGraphLoop c children spacing (i + 1) g
  else g

/-- `process()` for an `ElkGraph` with the `ElkGraphAdapters` (`calculateNodeMargins` of
`NodeMicroLayout`): the margins of the children of `graph`, in order. Runs in a single `modify`
pass without per-node `IO.Ref` traffic. -/
def processElkGraph (c : NodeMarginCalculator) (graph : NodeId) : ElkM Unit :=
  modify fun g =>
    let nd := g.node graph
    let children := nd.children
    let spacing := nd.props.getD CoreOptions.SPACING_LABEL_NODE fl0p0
    processElkGraphLoop c children spacing 0 g

end NodeMarginCalculator

end Elk.Alg.Common.NodeSpacing
