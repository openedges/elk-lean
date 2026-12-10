import Elk.Alg.Layered.LayeredPhases
import Elk.Alg.Layered.Options.LayeredOptions
import Elk.Core.Util.Sort
/-!
# `org.eclipse.elk.alg.layered.p2layers.BreadthFirstModelOrderLayerer` (elk-rs `breadth_first_model_order_layerer.rs`)

Assigns layers in model order: the real nodes are visited by ascending `MODEL_ORDER` (stable);
a node goes into the current layer unless one of its predecessors (directly or through a label
dummy) is already in it, in which case a new label dummy layer and a new current layer are
appended. Unplaced label dummies in front of the node go into the current dummy layer. Empty
layers are removed at the end and `Layer.id` is set to the layer index.

A real node without `MODEL_ORDER` fails like Java, whose sort comparator throws
`UnsupportedGraphException("The BF model order layer assigner requires all real nodes to have a model
order.")`: only with at least two real nodes (TimSort compares every element then; a single node is
never compared).
-/
namespace Elk.Alg.Layered.P2Layers

open Elk.Graph Elk.Core Elk.Core.Util Elk.Core.Alg
open Elk.Alg.Layered.Graph Elk.Alg.Layered.Options Elk.Alg.Layered.Intermediate LayeredM

namespace BreadthFirstModelOrderLayerer

/-- `BASELINE_PROCESSING_CONFIGURATION`. -/
def BASELINE_PROCESSING_CONFIGURATION : LayeredProcessorConfiguration :=
  (LayoutProcessorConfiguration.create : LayeredProcessorConfiguration)
    |>.addBefore .p1CycleBreaking .edgeAndLayerConstraintEdgeReverser
    |>.addBefore .p2Layering .layerConstraintPreprocessor
    |>.addBefore .p3NodeOrdering .layerConstraintPostprocessor

/-- The node owning the source port of `e`. -/
private def edgeSourceNode (a : LGraphArena) (e : LEdgeId) : Option LNodeId :=
  (a.edge e).source.bind fun p => (a.port p).owner

/-- Creates a layer and appends it to the graph. -/
private def newLayer (graph graphRef : LGraphId) : LayeredM LayerId := do
  let layer ← createLayer graphRef
  modifyGraph graph fun g => { g with layers := g.layers.push layer }
  return layer

/-- Whether the source of `edge` (or, for a label dummy source, the source of the dummy's first
incoming edge) lies in `currentLayer`. Java reads that first edge with
`getIncomingEdges().iterator().next()`: a label dummy without incoming edge (its edge came from a
`FIRST_SEPARATE` node, which `LayerConstraintPreprocessor` hid) fails with
`NoSuchElementException`. -/
def isConnectedTo (edge : LEdgeId) (currentLayer : LayerId) : LayeredM Bool := do
  let a ← get
  match edgeSourceNode a edge with
  | none => return false
  | some sourceNode =>
    let source := a.node sourceNode
    if source.type == .normal then
      return source.layer == some currentLayer
    else if source.type == .label then
      match (a.nodeIncomingEdges sourceNode)[0]? with
      | some labelEdge => return ((edgeSourceNode a labelEdge).bind fun n => (a.node n).layer) == some currentLayer
      | none => throw (IO.userError "java.util.NoSuchElementException")
    else return false

/-- Zero-allocation arena scan for `checkEdgesPointToLaterLayers`: returns the first `(node, target)`
pair where a non-self-loop outgoing edge targets a node in the same or an earlier layer. -/
private def findNonForwardEdge (a : LGraphArena) (graph : LGraphId) : Option (LNodeId × LNodeId) := Id.run do
  for layer in (a.graph graph).layers do
    let layerId := (a.layer layer).id
    for node in (a.layer layer).nodes do
      for port in (a.node node).ports do
        for edge in (a.port port).outgoingEdges do
          let some tgtPort := (a.edge edge).target | continue
          let some target := (a.port tgtPort).owner | continue
          if target == node then continue
          let some targetLayer := (a.node target).layer | continue
          if (a.layer targetLayer).id <= layerId then
            return some (node, target)
  return none

/-- `checkEdgesPointToLaterLayers()` (ELK 0.12.2 `#1219`): checks the postcondition that every
non-self-loop edge points to a strictly later layer (`target.layer.id > layer.id`). Throws
`UnsupportedGraphException` otherwise. Uses ELK Java's option id
`org.eclipse.elk.layered.cycleBreaking.strategy` so the exception text matches ELK Java. -/
def checkEdgesPointToLaterLayers (graph : LGraphId) : LayeredM Unit := do
  if let some (node, target) ← withArena (findNonForwardEdge · graph) then
    modify fun a => { a with errorNode := some node }
    let nodeStr ← withArena (·.nodeToString node)
    let targetStr ← withArena (·.nodeToString target)
    throwUnsupportedGraph
      s!"The BF model order layer assigner placed the edge from {nodeStr} to {targetStr} in the same or an earlier layer. It requires edges that follow the model order, which the cycle breaking strategy {CycleBreakingStrategy.modelOrder} (org.eclipse.elk.layered.cycleBreaking.strategy) ensures."

/-- `process(graph, monitor)`. -/
def process (graph : LGraphId) (monitor : ProgressMonitor) : LayeredM Unit := do
  let _ ← monitor.begin "Breadth first model order layering" 1.0
  let nodes := (← getGraph graph).layerlessNodes
  if nodes.isEmpty then
    monitor.done
    return
  let graphRef := (← nodeGraph nodes[0]!).getD graph
  let mut realNodes : Array (Int × LNodeId) := #[]
  let mut missingModelOrder := false
  for node in nodes do
    let nd ← getNode node
    if nd.type == .normal then
      missingModelOrder := missingModelOrder || nd.internal.modelOrder.isNone
      realNodes := realNodes.push (nd.internal.modelOrder.getD 0, node)
  -- Java throws from the sort's comparator, which runs only for two or more real nodes (and then
  -- compares every node at least once)
  if missingModelOrder && realNodes.size >= 2 then
    throwUnsupportedGraph "The BF model order layer assigner requires all real nodes to have a model order."
  realNodes := stableSort realNodes fun (x, _) (y, _) => compare x y
  let mut currentLayer ← newLayer graph graphRef
  let mut currentDummyLayer : Option LayerId := none
  let mut firstNode := true
  for (_, node) in realNodes do
    if firstNode then
      setNodeLayer node (some currentLayer)
      firstNode := false
      continue
    let incomingEdges ← withArena (·.nodeIncomingEdges node)
    for edge in incomingEdges do
      if ← isConnectedTo edge currentLayer then
        let dummyLayer ← newLayer graph graphRef
        currentDummyLayer := some dummyLayer
        currentLayer ← newLayer graph graphRef
    for edge in incomingEdges do
      let some sourceNode ← withArena (edgeSourceNode · edge) | continue
      let source ← getNode sourceNode
      if source.type == .label && source.layer.isNone then
        -- Java `setLayer(currentDummyLayer)`: `setLayer(null)` while no dummy layer exists yet
        -- leaves the dummy without a layer
        setNodeLayer sourceNode currentDummyLayer
    setNodeLayer node (some currentLayer)
  let layers := (← getGraph graph).layers
  let nonEmpty ← layers.filterM fun l => do return !(← getLayer l).nodes.isEmpty
  modifyGraph graph fun g => { g with layerlessNodes := #[], layers := nonEmpty }
  for h : index in [0:nonEmpty.size] do
    modifyLayer nonEmpty[index] fun l => { l with id := index }
  checkEdgesPointToLaterLayers graph
  monitor.done

/-- The `BreadthFirstModelOrderLayerer` phase. -/
def phase : LayeredPhase :=
  { name := "BreadthFirstModelOrderLayerer"
    process := process
    getLayoutProcessorConfiguration := fun _ => pure (some BASELINE_PROCESSING_CONFIGURATION) }

end BreadthFirstModelOrderLayerer

end Elk.Alg.Layered.P2Layers
