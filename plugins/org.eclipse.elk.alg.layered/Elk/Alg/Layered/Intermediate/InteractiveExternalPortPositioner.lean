import Elk.Alg.Layered.LayeredPhases
import Elk.Core.Util.Java
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.intermediate.InteractiveExternalPortPositioner`

For interactive layouts the external port dummies need coordinates before cycle breaking/layering:
western dummies (`FIRST_SEPARATE`) are put left of all normal nodes, eastern ones (`LAST_SEPARATE`)
right of them, both at the y centre of the node at the far end of the first connected edge; northern
(`TOP`) / southern (`BOTTOM`) dummies above / below all normal nodes, at the x coordinate of the
connected nodes. The bounding box of the normal nodes includes their `MARGINS` property.

As in Java (elk-rs before `945083aa` differed in all three points):
* the y coordinate comes from the first of all connected edges (`LNode.getConnectedEdges`: per port,
  incoming then outgoing), whose target (western) or source (eastern) node may be the dummy itself;
* the layer constraint and the in-layer constraint are exclusive (`break` after the first one that
  applies, in the order `FIRST_SEPARATE`, `LAST_SEPARATE`, `TOP`, `BOTTOM`);
* a north/south dummy whose port has incoming and outgoing edges fails with `IllegalStateException`,
  and a layerless node that is neither normal nor an external port dummy with
  `IllegalArgumentException`.

Slot: before phase 1.
-/

namespace Elk.Alg.Layered.Intermediate

open Elk.Graph Elk.Core Elk.Core.Alg Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Alg.Layered
  Elk.Alg.Layered.Graph Elk.Alg.Layered.Options LayeredM

namespace InteractiveExternalPortPositioner

/-- `ARBITRARY_SPACING`: the spacing between external port dummies and the other nodes. -/
def ARBITRARY_SPACING : Float := 10.0

/-- `findYCoordinate(dummy, funGetOtherNode)`: the y centre of the node that `targetSide` (the target
node, else the source node) gives for the first connected edge of the dummy. -/
def findYCoordinate (node : LNodeId) (targetSide : Bool) : LayeredM (Option Float) := do
  for edge in (← withArena (·.nodeConnectedEdges node)) do
    let ed ← getEdge edge
    let some port := (if targetSide then ed.target else ed.source) | return none
    let some other := (← getPort port).owner | return none
    let nd ← getNode other
    return some (nd.position.y + nd.size.y / fl2p0)
  return none

/-- `findNorthSouthPortXCoordinate(dummy)`: on the dummy's port, the minimum left border (minus
margin) of the targets of its outgoing edges, or the maximum right border (plus margin) of the
sources of its incoming edges. A port with both fails like Java. -/
def findNorthSouthPortXCoordinate (node : LNodeId) : LayeredM (Option Float) := do
  let some port := (← getNode node).ports[0]? | return none
  let pt ← getPort port
  if !pt.outgoingEdges.isEmpty && !pt.incomingEdges.isEmpty then
    throwIllegalState "Interactive layout does not support NORTH/SOUTH ports with incoming _and_ outgoing edges."
  if !pt.outgoingEdges.isEmpty then
    let mut min := Float.posInf
    for edge in pt.outgoingEdges do
      let some targetPort := (← getEdge edge).target | continue
      let some targetNode := (← getPort targetPort).owner | continue
      let nd ← getNode targetNode
      let margins := (nd.props.get CoreOptions.MARGINS).getD {}
      min := javaMin min (nd.position.x - margins.left)
    return some min
  if !pt.incomingEdges.isEmpty then
    let mut max := Float.negInf
    for edge in pt.incomingEdges do
      let some sourcePort := (← getEdge edge).source | continue
      let some sourceNode := (← getPort sourcePort).owner | continue
      let nd ← getNode sourceNode
      let margins := (nd.props.get CoreOptions.MARGINS).getD {}
      max := javaMax max (nd.position.x + nd.size.x + margins.right)
    return some max
  return none

/-- `process(layeredGraph, monitor)` body. -/
def run (graph : LGraphId) : LayeredM Unit := do
  let gr ← getGraph graph
  if !gr.internal.graphProperties.contains .externalPorts then return
  let nodes := gr.layerlessNodes
  let mut minX := Float.posInf
  let mut maxX := Float.negInf
  let mut minY := Float.posInf
  let mut maxY := Float.negInf
  for node in nodes do
    let nd ← getNode node
    if nd.type == .normal then
      let pos := nd.position
      let size := nd.size
      let margins := (nd.props.get CoreOptions.MARGINS).getD {}
      minX := javaMin minX (pos.x - margins.left)
      maxX := javaMax maxX (pos.x + size.x + margins.right)
      minY := javaMin minY (pos.y - margins.top)
      maxY := javaMax maxY (pos.y + size.y + margins.bottom)
  for node in nodes do
    let nd ← getNode node
    if nd.type == .normal then continue
    if nd.type != .externalPort then
      throwIllegalArgument s!"The node type {ElkEnum.javaName nd.type} is not supported by the class org.eclipse.elk.alg.layered.intermediate.InteractiveExternalPortPositioner"
    match nd.props.get LayeredOptions.LAYERING_LAYER_CONSTRAINT with
    | some .firstSeparate =>
      -- a WEST port
      modifyNode node fun x => { x with position := { x.position with x := minX - ARBITRARY_SPACING } }
      if let some y ← findYCoordinate node true then
        modifyNode node fun x => { x with position := { x.position with y := y } }
    | some .lastSeparate =>
      -- an EAST port
      modifyNode node fun x => { x with position := { x.position with x := maxX + ARBITRARY_SPACING } }
      if let some y ← findYCoordinate node false then
        modifyNode node fun x => { x with position := { x.position with y := y } }
    | _ =>
      match nd.internal.inLayerConstraint with
      | .top =>
        if let some x ← findNorthSouthPortXCoordinate node then
          modifyNode node fun n => { n with position := { n.position with x := x + ARBITRARY_SPACING } }
        modifyNode node fun n => { n with position := { n.position with y := minY - ARBITRARY_SPACING } }
      | .bottom =>
        if let some x ← findNorthSouthPortXCoordinate node then
          modifyNode node fun n => { n with position := { n.position with x := x + ARBITRARY_SPACING } }
        modifyNode node fun n => { n with position := { n.position with y := maxY + ARBITRARY_SPACING } }
      | .none => pure ()

/-- The `InteractiveExternalPortPositioner`. -/
def processor : LayeredProcessor :=
  { name := "InteractiveExternalPortPositioner"
    process := fun graph _monitor => run graph }

end InteractiveExternalPortPositioner

builtin_initialize registerInteractiveExternalPortPositioner : Unit ←
  IntermediateProcessorStrategy.register .interactiveExternalPortPositioner InteractiveExternalPortPositioner.processor

end Elk.Alg.Layered.Intermediate
