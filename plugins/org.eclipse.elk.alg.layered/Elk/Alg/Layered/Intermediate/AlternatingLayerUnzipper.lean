import Elk.Alg.Layered.LayeredPhases
import Elk.Alg.Layered.Options.LayeredOptions
import Elk.Alg.Layered.Intermediate.LongEdgeSplitter
/-!
# `org.eclipse.elk.alg.layered.intermediate.unzipping.AlternatingLayerUnzipper`

Port of Java `intermediate/unzipping/AlternatingLayerUnzipper.java` (elk-rs
`intermediate/alternating_layer_unzipper.rs`; this port keeps it in the `intermediate` package
like Rust). Splits each layer into `N` (`LAYER_UNZIPPING_LAYER_SPLIT`, minimum over the layer's
nodes, `getLayerSplitProperty`) sub-layers by moving the nodes alternately into the sub-layers and
splitting the edges that now span several layers with long-edge dummies (`shiftNode`, with
`LongEdgeSplitter.splitEdge`). Placeholder nodes keep the order of the remaining nodes during the
process and are removed at the end.

Everything follows Java `process` and `shiftNode`, also for split values that the option's lower
bound `1` excludes (the bound is not checked when a graph is laid out) — unlike elk-rs, which
skips layers with `N <= 0`, guards the empty-layer heuristic and clamps the insertion index:
* `targetLayer % N` is Java's `int` remainder (`Int.jmod`): `N = 0` throws
  `java.lang.ArithmeticException: / by zero` at the first node of a non-empty layer, and a negative
  `N` yields target layers `0 .. |N| - 1`, so `subLayers.get(targetLayer)` throws
  `IndexOutOfBoundsException: Index t out of bounds for length 1` once `t > 0`;
* `insertionLayerOffset += N - 1` and the insertion indices are `int` arithmetic, so a negative `N`
  moves the indices of later new layers down, and `graph.getLayers().add(index, layer)` throws
  `IndexOutOfBoundsException: Index: i, Size: s` for an index outside `0 .. size`;
* `N = Integer.MIN_VALUE` makes `N - 1` wrap to `Integer.MAX_VALUE`, and the loop that creates the
  `N - 1` new layers runs out of heap: `java.lang.OutOfMemoryError: Java heap space` (thrown right
  away instead of creating the layers);
* the `MINIMIZE_EDGE_LENGTH` heuristic divides by the node count also for an empty layer
  (`0.0 / 0` is `NaN`, so the layer is not skipped);
* removed placeholders leave their layer's node list only (Java `ListIterator.remove`; their
  `layer` field keeps the layer, as in Java);
* the progress monitor is neither begun nor done (Java calls neither).
-/
namespace Elk.Alg.Layered.Intermediate

open Elk.Graph Elk.Core Elk.Core.Alg Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Alg.Layered
  Elk.Alg.Layered.Graph Elk.Alg.Layered.Options LayeredM

namespace AlternatingLayerUnzipper

/-! ## Unzipper -/

/-- `getLayerSplitProperty(layer)`: the minimum `LAYER_UNZIPPING_LAYER_SPLIT` stored on the
layer's nodes, else the option default (`2`). -/
def layerSplitProperty (layer : LayerId) : LayeredM Int := do
  let mut layerSplit : Int := 2147483647
  let mut propertyUnset := true
  for n in (← getLayer layer).nodes do
    let nd ← getNode n
    if nd.props.has LayeredOptions.LAYER_UNZIPPING_LAYER_SPLIT then
      propertyUnset := false
      let nodeValue := nd.props.getD LayeredOptions.LAYER_UNZIPPING_LAYER_SPLIT 1
      layerSplit := if layerSplit < nodeValue then layerSplit else nodeValue
  if propertyUnset then
    return LayeredOptions.LAYER_UNZIPPING_LAYER_SPLIT.default.getD 2
  return layerSplit

/-- `getResetOnLongEdgesProperty(layer)`: `false` as soon as one node stores `false`. -/
def resetOnLongEdgesProperty (layer : LayerId) : LayeredM Bool := do
  for n in (← getLayer layer).nodes do
    let nd ← getNode n
    if nd.props.has LayeredOptions.LAYER_UNZIPPING_RESET_ON_LONG_EDGES then
      if !nd.props.getD LayeredOptions.LAYER_UNZIPPING_RESET_ON_LONG_EDGES true then
        return false
  return true

/-- `getMinimizeEdgeLengthProperty(layer)`: `true` as soon as one node stores `true`. -/
def minimizeEdgeLengthProperty (layer : LayerId) : LayeredM Bool := do
  for n in (← getLayer layer).nodes do
    let nd ← getNode n
    if nd.props.has LayeredOptions.LAYER_UNZIPPING_MINIMIZE_EDGE_LENGTH then
      if nd.props.getD LayeredOptions.LAYER_UNZIPPING_MINIMIZE_EDGE_LENGTH false then
        return true
  return false

/-- `createDummyNode(graph, edge)`: a `LONG_EDGE` dummy with `ORIGIN := edge` and
`PORT_CONSTRAINTS := FIXED_POS`. -/
def createDummyNode (graph : LGraphId) (edgeToSplit : LEdgeId) : LayeredM LNodeId :=
  createNode graph { type := .longEdge,
                     props := PropertyMap.empty.set LayeredOptions.PORT_CONSTRAINTS .fixedPos,
                     internal := { origin := some (.lEdge edgeToSplit) } }

/-- The `if (index > layer.getNodes().size()) setLayer(layer) else setLayer(index, layer)` blocks of
`shiftNode`: appends when `index` exceeds the layer size, else inserts at `index`. -/
def placeNodeAtIndex (n : LNodeId) (layer : LayerId) (index : Nat) : LayeredM Unit := do
  if index > (← getLayer layer).nodes.size then
    setNodeLayer n (some layer)
  else
    setNodeLayerAtIndex n index (some layer)

/-- Java `List.get(index)` on an `ArrayList` of `size` elements: `IndexOutOfBoundsException` outside
`0 .. size - 1`. -/
private def checkListIndex (index : Int) (size : Nat) : LayeredM Unit := do
  if index < 0 || index >= size then
    throwJava indexOutOfBoundsExceptionClass s!"Index {index} out of bounds for length {size}"

/-- `shiftNode(graph, subLayers, targetLayer, nodeIndex)`: moves the node at `nodeIndex` of the
first sub-layer into sub-layer `targetLayer` (`subLayers.get(targetLayer)` throws when
`targetLayer` is not a sub-layer index), splits its incoming edges (in reverse order) over the
preceding sub-layers and its outgoing edges over the following ones, adds placeholders, and
returns the number of new nodes in the first sub-layer minus one (at least `0`). -/
def shiftNode (graph : LGraphId) (subLayers : Array LayerId) (targetLayer : Int) (nodeIndex : Nat) :
    LayeredM Nat := do
  let firstNodes := (← getLayer subLayers[0]!).nodes
  checkListIndex nodeIndex firstNodes.size
  let node := firstNodes[nodeIndex]!
  if targetLayer > 0 then
    checkListIndex targetLayer subLayers.size
    setNodeLayer node (some subLayers[targetLayer.toNat]!)
  -- `targetLayer` is a sub-layer index from here on (`0` when it is not positive: Java's loops up to
  -- `targetLayer` do not run for a negative one, which `% N` never yields)
  let target := targetLayer.toNat
  let mut edgeCount := 0
  let mut noIncomingEdges := true
  let reversedIncomingEdges := (← withArena (·.nodeIncomingEdges node)).reverse
  for incomingEdge in reversedIncomingEdges do
    noIncomingEdges := false
    let mut nextEdgeToSplit := incomingEdge
    for layerIndex in [0:target] do
      let layer := subLayers[layerIndex]!
      let dummyNode ← createDummyNode graph nextEdgeToSplit
      placeNodeAtIndex dummyNode layer (nodeIndex + edgeCount)
      nextEdgeToSplit ← LongEdgeSplitter.splitEdge nextEdgeToSplit dummyNode
    if target > 0 then
      edgeCount := edgeCount + 1
  if noIncomingEdges then
    for layerIndex in [0:target] do
      let layer := subLayers[layerIndex]!
      let dummyNode ← createNode graph { type := .placeholder }
      placeNodeAtIndex dummyNode layer (nodeIndex + edgeCount)
    if target > 0 then
      edgeCount := edgeCount + 1
  let mut extraEdge := false
  let outgoingEdges ← withArena (·.nodeOutgoingEdges node)
  for outgoingEdge in outgoingEdges do
    let mut nextEdgeToSplit := outgoingEdge
    for layerIndex in [target + 1:subLayers.size] do
      let layer := subLayers[layerIndex]!
      let dummyNode ← createDummyNode graph nextEdgeToSplit
      setNodeLayer dummyNode (some layer)
      nextEdgeToSplit ← LongEdgeSplitter.splitEdge nextEdgeToSplit dummyNode
    if extraEdge then
      for layerIndex in [0:target + 1] do
        let layer := subLayers[layerIndex]!
        let placeholder ← createNode graph { type := .nonshiftingPlaceholder }
        placeNodeAtIndex placeholder layer (nodeIndex + 1)
      edgeCount := edgeCount + 1
    extraEdge := true
  return if edgeCount > 0 then edgeCount - 1 else 0

/-- The "remove unconnected placeholder nodes" loop of `process`: every
`PLACEHOLDER`/`NONSHIFTING_PLACEHOLDER` leaves its layer's node list (`ListIterator.remove`; the
node's `layer` field is not reset, as in Java). -/
def removeUnconnectedPlaceholderNodes (graph : LGraphId) : LayeredM Unit := do
  for layer in (← getGraph graph).layers do
    let mut kept : Array LNodeId := #[]
    let mut removed := false
    for n in (← getLayer layer).nodes do
      let t := (← getNode n).type
      if t == .placeholder || t == .nonshiftingPlaceholder then
        removed := true
      else
        kept := kept.push n
    if removed then
      modifyLayer layer fun l => { l with nodes := kept }

/-- The `MINIMIZE_EDGE_LENGTH` heuristic of `process`: `true` when the layer should *not* be split
(`maxWidth / averageHeight >= nodeCount / 4.0`). For an empty layer the average height is
`0.0 / 0 = NaN`, so the comparison is `false` and the layer is not skipped, as in Java. -/
def skipByEdgeLengthHeuristic (graph : LGraphId) (layer : LayerId) : LayeredM Bool := do
  let layerNodes := (← getLayer layer).nodes
  let mut maxWidth : Float := 0.0
  let mut averageHeight : Float := 0.0
  for n in layerNodes do
    let nd ← getNode n
    maxWidth := javaMax maxWidth nd.size.x
    averageHeight := averageHeight + nd.size.y
  let count := layerNodes.size.toFloat
  averageHeight := averageHeight / count
  let props := (← getGraph graph).props
  let edgeNodeBetweenLayers := props.getD LayeredOptions.SPACING_EDGE_NODE_BETWEEN_LAYERS 0.0
  let edgeEdgeBetweenLayers := props.getD LayeredOptions.SPACING_EDGE_EDGE_BETWEEN_LAYERS 0.0
  let nodeNodeBetweenLayers := props.getD LayeredOptions.SPACING_NODE_NODE_BETWEEN_LAYERS 0.0
  let nodeNode := props.getD LayeredOptions.SPACING_NODE_NODE 0.0
  let edgeNode := props.getD LayeredOptions.SPACING_EDGE_NODE 0.0
  maxWidth := maxWidth + javaMax (2.0 * edgeNodeBetweenLayers) (javaMax (count * edgeEdgeBetweenLayers) nodeNodeBetweenLayers)
  averageHeight := averageHeight + javaMax nodeNode edgeNode
  return maxWidth / averageHeight >= count / 4.0

/-- Distributes the nodes of `subLayers[0]` over the sub-layers: the `j`/`nodeIndex`/`targetLayer`
loop of `process` (`targetLayer % N` is Java's `int` remainder; `N = 0` throws
`ArithmeticException: / by zero`; `subLayers.get(0).getNodes().get(nodeIndex)` throws
`IndexOutOfBoundsException` past the end). -/
def unzipLayer (graph : LGraphId) (subLayers : Array LayerId) (n : Int) (resetOnLongEdges : Bool) :
    LayeredM Unit := do
  let nodesInLayer : Int := (← getLayer subLayers[0]!).nodes.size
  let mut j : Int := 0
  let mut nodeIndex : Int := 0
  let mut targetLayer : Int := 0
  while j < nodesInLayer do
    let firstNodes := (← getLayer subLayers[0]!).nodes
    checkListIndex nodeIndex firstNodes.size
    let node := firstNodes[nodeIndex.toNat]!
    let nodeType := (← getNode node).type
    if nodeType != .nonshiftingPlaceholder then
      if n == 0 then throwJava "java.lang.ArithmeticException" "/ by zero"
      let shifted ← shiftNode graph subLayers (Int.jmod targetLayer n) nodeIndex.toNat
      nodeIndex := nodeIndex + shifted
    else
      j := j - 1
      targetLayer := targetLayer - 1
    if resetOnLongEdges && nodeType == .longEdge then
      targetLayer := -1
    j := j + 1
    nodeIndex := nodeIndex + 1
    targetLayer := targetLayer + 1

/-- `AlternatingLayerUnzipper.process(graph, monitor)`. Java does not use the progress monitor
(neither `begin` nor `done`). -/
def process (graph : LGraphId) (_monitor : ProgressMonitor) : LayeredM Unit := do
  let mut insertionLayerOffset : Int := 1
  let mut newLayers : Array (LayerId × Int) := #[]
  let originalLayers := (← getGraph graph).layers
  for i in [0:originalLayers.size] do
    let layer := originalLayers[i]!
    let n ← layerSplitProperty layer
    let resetOnLongEdges ← resetOnLongEdgesProperty layer
    let minimizeEdgeLength ← minimizeEdgeLengthProperty layer
    if minimizeEdgeLength then
      if (← skipByEdgeLengthHeuristic graph layer) then continue
    let layerNodeCount := (← getLayer layer).nodes.size
    if (layerNodeCount : Int) >= n then
      -- `N - 1` in `int`: `Integer.MIN_VALUE - 1` wraps to `Integer.MAX_VALUE`, and Java runs out of
      -- heap creating that many layers
      let nMinusOne := Int.wrap32 (n - 1)
      if nMinusOne == 2147483647 && n < 0 then
        throwJava "java.lang.OutOfMemoryError" "Java heap space"
      let mut subLayers : Array LayerId := #[layer]
      for j in [0:nMinusOne.toNat] do
        let newLayer ← createLayer graph
        newLayers := newLayers.push (newLayer, Int.wrap32 (Int.wrap32 (i + j) + insertionLayerOffset))
        subLayers := subLayers.push newLayer
      insertionLayerOffset := Int.wrap32 (insertionLayerOffset + nMinusOne)
      unzipLayer graph subLayers n resetOnLongEdges
  for (newLayer, insertionIndex) in newLayers do
    let size := (← getGraph graph).layers.size
    if insertionIndex < 0 || insertionIndex > size then
      throwJava indexOutOfBoundsExceptionClass s!"Index: {insertionIndex}, Size: {size}"
    modifyGraph graph fun g => { g with layers := g.layers.insertIdx! insertionIndex.toNat newLayer }
  removeUnconnectedPlaceholderNodes graph

/-- `AlternatingLayerUnzipper` as a layered processor. -/
def processor : LayeredProcessor :=
  { name := "AlternatingLayerUnzipper", process := process }

end AlternatingLayerUnzipper

builtin_initialize registerAlternatingLayerUnzipper : Unit ←
  IntermediateProcessorStrategy.register .alternatingLayerUnzipper AlternatingLayerUnzipper.processor

end Elk.Alg.Layered.Intermediate
