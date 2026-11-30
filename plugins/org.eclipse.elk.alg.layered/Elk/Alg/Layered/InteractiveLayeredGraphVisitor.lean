import Elk.Graph
import Elk.Core.Options
import Elk.Core.Util.GraphElementVisitor
import Elk.Core.Util.Sort
import Elk.Core.Util.Java
import Elk.Core.Util.JavaSort
import Elk.Core.Util.FloatConst
import Elk.Alg.Layered.Options.LayeredOptions
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.InteractiveLayeredGraphVisitor`

Port of `org.eclipse.elk.alg.layered.InteractiveLayeredGraphVisitor` (ELK Java 0.12.2, including
`#1221` `removeConstraintToOtherLayer`). Visits a root `ElkNode`, translates `LayerConstraint`
(`FIRST`/`LAST`) into `LayerChoiceConstraint`, computes layers and in-layer order honouring
`LAYERING_LAYER_CHOICE_CONSTRAINT`, `CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT`,
`CROSSING_MINIMIZATION_IN_LAYER_PRED_OF` and `CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF`, assigns
pseudo coordinates (`x`/`y` along the layout direction and `LayeredOptions.POSITION` orthogonal to
it), and configures the interactive strategies for the subsequent layout run.

All `ElkGraph` mutations go through `ElkM` helpers (arena + `NodeId`, no shared whole-graph
bindings across writes). Sorting uses `stableSort` for consistent integer comparators and
`javaSortBy` (JDK 21 `TimSort`) for Java's truncating `(int) (a - b)` coordinate comparator.
-/
namespace Elk.Alg.Layered

open Elk.Graph Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Alg.Layered.Options

namespace InteractiveLayeredGraphVisitor

/-- `InteractiveLayeredGraphVisitor.PSEUDO_POSITION_SPACING` (`Integer.MAX_VALUE`): large spacing
between pseudo coordinates so size changes in the interactive run do not cause overlaps. -/
def PSEUDO_POSITION_SPACING : Int := 2147483647

/-- `InteractiveLayeredGraphVisitor.LAST_LAYER_INDEX` (`Integer.MAX_VALUE`): sentinel layer choice
constraint used when translating `LayerConstraint.LAST`. -/
def LAST_LAYER_INDEX : Int := 2147483647

/-- Removes property `p` from `node` (Java `node.setProperty(p, null)`). -/
private def removeNodeProp {α : Type} (node : NodeId) (p : Property α) : ElkM Unit :=
  ElkM.modifyNode node fun n => { n with props := n.props.remove p }

/-- Inserts `v` at index `idx` of `arr` (appending when `idx ≥ arr.size`). -/
private def insertAt {α : Type} (arr : Array α) (idx : Nat) (v : α) : Array α :=
  if idx >= arr.size then arr.push v
  else arr.extract 0 idx ++ #[v] ++ arr.extract idx arr.size

/-- Stably sorts `nodes` by ascending value of an `Int` property (default `fallback`). -/
private def sortByIntProp (nodes : Array NodeId) (prop : Property Int) (fallback : Int) :
    ElkM (Array NodeId) := do
  let mut keyed : Array (NodeId × Int) := Array.mkEmpty nodes.size
  for n in nodes do
    let v ← ElkM.getNodePropD n prop fallback
    keyed := keyed.push (n, v)
  return (stableSort keyed fun a b => compare a.2 b.2).map (·.1)

/-- `getElkNode(nodes, id)`: returns the first node in `nodes` whose identifier equals `id`. -/
def getElkNode (nodes : Array NodeId) (id : String) : ElkM (Option NodeId) := do
  for n in nodes do
    if (← ElkM.getNode n).identifier == some id then
      return some n
  return none

/-- `removeConstraintToOtherLayer(node, property, nodesOfLayer)` (`#1221`): removes the relative
constraint `property` of `node` if its target is not one of `nodesOfLayer`. -/
def removeConstraintToOtherLayer (node : NodeId) (property : Property String)
    (nodesOfLayer : Array NodeId) : ElkM Unit := do
  if ← ElkM.hasNodeProp node property then
    match ← ElkM.getNodeProp node property with
    | some targetId =>
      if (← getElkNode nodesOfLayer targetId).isNone then
        removeNodeProp node property
    | none =>
      removeNodeProp node property

/-- `getChainByLayerNodes(node, layerNodes)`: returns the contiguous chain of nodes connected to
`node` by relative constraints in `layerNodes`, ordered by their position in the layer. -/
def getChainByLayerNodes (node : NodeId) (layerNodes : Array NodeId) : ElkM (Array NodeId) := do
  let some pos := layerNodes.findIdx? (· == node) | return #[node]
  let mut prefixRev : Array NodeId := #[]
  let mut i := pos
  while i > 0 do
    i := i - 1
    let leftHasPred ← ElkM.hasNodeProp layerNodes[i]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    let rightHasSucc ← ElkM.hasNodeProp layerNodes[i + 1]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    if leftHasPred || rightHasSucc then
      prefixRev := prefixRev.push layerNodes[i]!
    else
      break
  let mut chainNodes := prefixRev.reverse.push node
  for j in [pos + 1:layerNodes.size] do
    let curHasSucc ← ElkM.hasNodeProp layerNodes[j]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    let prevHasPred ← ElkM.hasNodeProp layerNodes[j - 1]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    if curHasSucc || prevHasPred then
      chainNodes := chainNodes.push layerNodes[j]!
    else
      break
  return chainNodes

/-- `getChainByAllNodes(node, allNodes)`: collects `node` and the nodes reachable from it via
relative constraints (unsorted). Matches ELK Java (`IN_LAYER_PRED_OF` is followed in both loops). -/
def getChainByAllNodes (node : NodeId) (allNodes : Array NodeId) : ElkM (Array NodeId) := do
  let mut chain : Array NodeId := #[node]
  let mut succName ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
  let mut predName ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
  let mut guard := 0
  while succName.isSome && guard <= allNodes.size do
    guard := guard + 1
    let some name := succName | break
    let some succNode ← getElkNode allNodes name | break
    chain := chain.push succNode
    succName ← ElkM.getNodeProp succNode LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
  guard := 0
  while predName.isSome && guard <= allNodes.size do
    guard := guard + 1
    let some name := predName | break
    let some predNode ← getElkNode allNodes name | break
    chain := chain.push predNode
    -- Java line 973 follows IN_LAYER_PRED_OF here as well
    predName ← ElkM.getNodeProp predNode LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
  return chain

/-- `sortRCNodes(nodesWithRC, allNodes, nodesWithoutC)`: orders `nodesWithRC` so that referenced
nodes with relative constraints come first; breaks cycles by clearing one constraint and moving
that node to `nodesWithoutC`. Returns `(sortedRC, updatedNodesWithoutC)`. -/
def sortRCNodes (nodesWithRC allNodes nodesWithoutC : Array NodeId) :
    ElkM (Array NodeId × Array NodeId) := do
  let mut nodesWithRC := nodesWithRC
  let mut nodesWithoutC := nodesWithoutC
  let mut nodes : Array NodeId := #[]
  while !nodesWithRC.isEmpty do
    let mut circle := true
    let mut i := 0
    while i < nodesWithRC.size do
      let cur := nodesWithRC[i]!
      let target ←
        if ← ElkM.hasNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
          match ← ElkM.getNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF with
          | some id => getElkNode allNodes id
          | none => pure none
        else
          match ← ElkM.getNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF with
          | some id => getElkNode allNodes id
          | none => pure none
      let inRC := match target with
        | some t => nodesWithRC.contains t
        | none => false
      if !inRC then
        nodes := nodes.push cur
        nodesWithRC := nodesWithRC.eraseIdx! i
        circle := false
      else
        i := i + 1
    if circle then
      let cur := nodesWithRC[0]!
      if ← ElkM.hasNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
        removeNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
      else
        removeNodeProp cur LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
      nodesWithRC := nodesWithRC.eraseIdx! 0
      nodesWithoutC := nodesWithoutC.push cur
  return (nodes, nodesWithoutC)

/-- `sortNodesInLayer(nodesWithPositionConstraint, nodes, direction)`: sorts
`nodesWithPositionConstraint` by `CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT` and `nodes`
by their orthogonal coordinate (`y` for horizontal/undefined, `x` for vertical) using Java's
truncating `(int) (a - b)` comparator with JDK 21 `TimSort`. -/
def sortNodesInLayer (nodesWithPositionConstraint nodes : Array NodeId) (direction : Direction) :
    ElkM (Array NodeId × Array NodeId) := do
  let sortedPC ← sortByIntProp nodesWithPositionConstraint
    LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
  let mut keyedNodes : Array (NodeId × Float) := Array.mkEmpty nodes.size
  for n in nodes do
    let nd ← ElkM.getNode n
    let coord := match direction with
      | .undefined | .right | .left => nd.y
      | .down | .up => nd.x
    keyedNodes := keyedNodes.push (n, coord)
  let sortedNodes ← match javaSortBy keyedNodes (fun a b =>
      let diff := a.2 - b.2
      if diff <= -fl1p0 then .lt else if diff >= fl1p0 then .gt else .eq) with
    | .ok r => pure (r.map (·.1))
    | .error _ => throw (IO.userError JavaSort.contractViolationError)
  return (sortedPC, sortedNodes)

/-- `swapNodes(nodes, position)`: shifts nodes past a relative-constraint chain so that inserting
at `position` does not interrupt nodes connected by a relative constraint. -/
def swapNodes (nodes : Array NodeId) (position : Nat) : ElkM (Array NodeId) := do
  if position == 0 || position >= nodes.size then return nodes
  let mut nodes := nodes
  let pred := nodes[position - 1]!
  let succ := nodes[position]!
  let mut chain ← getChainByLayerNodes pred nodes
  if let some count := chain.findIdx? (· == succ) then
    let mut endIdx := position + (chain.size - count)
    let mut toSwap : Array NodeId := #[]
    let mut i := 0
    while i < count do
      if endIdx >= nodes.size then break
      let currentNode := nodes[endIdx]!
      chain ← getChainByLayerNodes currentNode nodes
      if chain.size + i <= count then
        let c := chain
        nodes := nodes.filter fun n => !c.contains n
        toSwap := toSwap ++ c
        i := i + c.size
      else
        endIdx := endIdx + chain.size
        i := i + 1
    let insertPos := position - count
    nodes := nodes.extract 0 insertPos ++ toSwap ++ nodes.extract insertPos nodes.size
  return nodes

/-- `handleNodesWithPCAndRC`: propagates `CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT` from
nodes that have both position and relative constraints to their relative-constraint targets.
Returns `(updatedNodesWithoutC, updatedNodesWithRC, updatedNodesWithPC)`. -/
def handleNodesWithPCAndRC (allNodes nodes nodesWithRC nodesWithPositionConstraint
    nodesWithPCAndRC : Array NodeId) : ElkM (Array NodeId × Array NodeId × Array NodeId) := do
  let mut nodes := nodes
  let mut nodesWithRC := nodesWithRC
  let mut nodesWithPositionConstraint := nodesWithPositionConstraint
  let mut nodesWithPCAndRC := nodesWithPCAndRC
  let mut i := 0
  while i < nodesWithPCAndRC.size do
    let node := nodesWithPCAndRC[i]!
    i := i + 1
    nodesWithPositionConstraint := nodesWithPositionConstraint.push node
    let mut targets : Array (NodeId × Int) := #[]
    let val ← ElkM.getNodePropD node LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
    if ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
      if let some predId ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
        if let some t ← getElkNode allNodes predId then
          targets := targets.push (t, val + 1)
      removeNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    if ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF then
      if let some succId ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF then
        if let some t ← getElkNode allNodes succId then
          targets := targets.push (t, val - 1)
      removeNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    for (target, tVal) in targets do
      if !nodesWithPositionConstraint.contains target then
        ElkM.setNodeProp target LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT tVal
        if !nodesWithRC.contains target then
          nodesWithPositionConstraint := nodesWithPositionConstraint.push target
          nodes := nodes.erase target
        else
          nodesWithPCAndRC := nodesWithPCAndRC.push target
          nodesWithRC := nodesWithRC.erase target
  return (nodes, nodesWithRC, nodesWithPositionConstraint)

/-- Resolves a `ConnectableId` to its owning `NodeId` (the node itself or the port's parent). -/
private def shapeOwner (shape : ConnectableId) : ElkM (Option NodeId) := do
  match shape with
  | .node n => return some n
  | .port p => return (← ElkM.getPort p).parent

/-- `shiftOtherNodes(movedNode, layer, layerNodes, incoming)`: shifts nodes connected to `movedNode`
in the same layer to `layer + 1` (recursively) so that no in-layer edges remain. -/
partial def shiftOtherNodes (movedNode : NodeId) (layer : Nat) (layerNodes : Array (Array NodeId))
    (incoming : Bool) : ElkM (Array (Array NodeId)) := do
  if layer >= layerNodes.size then return layerNodes
  let some root := (← ElkM.getNode movedNode).parent | return layerNodes
  let containedEdges := (← ElkM.getNode root).containedEdges
  let mut edges : Array EdgeId := #[]
  for edge in containedEdges do
    let ed ← ElkM.getEdge edge
    let shapes := if incoming then ed.targets else ed.sources
    for shape in shapes do
      let matchesMoved ← match shape with
        | .node n => pure (n == movedNode)
        | .port p => pure ((← ElkM.getPort p).parent == some movedNode)
      if matchesMoved then
        edges := edges.push edge
  let mut layerNodes := layerNodes
  for edge in edges do
    let ed ← ElkM.getEdge edge
    let firstOpt := if incoming then ed.sources[0]? else ed.targets[0]?
    let some first := firstOpt | continue
    let some node ← shapeOwner first | continue
    if layerNodes[layer]!.contains node then
      layerNodes := layerNodes.modifyIn layer (·.erase node)
      ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_ID ((layer + 1 : Nat) : Int)
      if layer + 1 < layerNodes.size then
        layerNodes := layerNodes.modifyIn (layer + 1) (·.push node)
        layerNodes ← shiftOtherNodes node (layer + 1) layerNodes false
        layerNodes ← shiftOtherNodes node (layer + 1) layerNodes true
      else
        layerNodes := layerNodes.push #[node]
  return layerNodes

/-- `initialLayers(nodes)`: groups `nodes` into layers based on their `LAYERING_LAYER_ID` from the
previous layout run, densely renumbering their layer ids starting at `0`. -/
def initialLayers (nodes : Array NodeId) : ElkM (Array (Array NodeId)) := do
  let mut keyed : Array (NodeId × Int) := Array.mkEmpty nodes.size
  for n in nodes do
    let lid ← ElkM.getNodePropD n LayeredOptions.LAYERING_LAYER_ID (-1)
    keyed := keyed.push (n, lid)
  let sorted := stableSort keyed fun a b => compare a.2 b.2
  let mut layerNodes : Array (Array NodeId) := #[]
  let mut nodesOfLayer : Array NodeId := #[]
  let mut layerId : Int := 0
  let mut currentLayer : Int := -1
  for (node, layer) in sorted do
    if layer > currentLayer then
      if !nodesOfLayer.isEmpty then
        layerNodes := layerNodes.push nodesOfLayer
        layerId := layerId + 1
      nodesOfLayer := #[]
      currentLayer := layer
    if !(← ElkM.hasNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT) then
      ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_ID layerId
      nodesOfLayer := nodesOfLayer.push node
  if !nodesOfLayer.isEmpty then
    layerNodes := layerNodes.push nodesOfLayer
  return layerNodes

/-- `updateListsForLayerAssignment`: propagates `LAYERING_LAYER_CHOICE_CONSTRAINT` from nodes
carrying both relative and layer constraints to their relative-constraint targets. Returns
`(updatedNodesWithLayerConstraint, updatedNodesWithRC, updatedNodesWithoutC)`. -/
def updateListsForLayerAssignment (nodesWithRCAndLC nodes nodesWithLayerConstraint nodesWithRC
    nodesWithoutC : Array NodeId) : ElkM (Array NodeId × Array NodeId × Array NodeId) := do
  let mut nodesWithRCAndLC := nodesWithRCAndLC
  let mut nodesWithLayerConstraint := nodesWithLayerConstraint
  let mut nodesWithRC := nodesWithRC
  let mut nodesWithoutC := nodesWithoutC
  let mut i := 0
  while i < nodesWithRCAndLC.size do
    let node := nodesWithRCAndLC[i]!
    i := i + 1
    nodesWithLayerConstraint := nodesWithLayerConstraint.push node
    let mut targets : Array NodeId := #[]
    if ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
      if let some predId ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
        if let some t ← getElkNode nodes predId then
          targets := targets.push t
    if ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF then
      if let some succId ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF then
        if let some t ← getElkNode nodes succId then
          targets := targets.push t
    for target in targets do
      if !(← ElkM.hasNodeProp target LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT) then
        if let some val ← ElkM.getNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT then
          ElkM.setNodeProp target LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT val
          if !nodesWithRC.contains target then
            nodesWithLayerConstraint := nodesWithLayerConstraint.push target
            nodesWithoutC := nodesWithoutC.erase target
          else
            nodesWithRCAndLC := nodesWithRCAndLC.push target
            nodesWithRC := nodesWithRC.erase target
  return (nodesWithLayerConstraint, nodesWithRC, nodesWithoutC)

/-- `assignLayersToNodesWithProperty(nodesWithLayerConstraint, layering)`: inserts constrained
nodes into `layering` according to `LAYERING_LAYER_CHOICE_CONSTRAINT`, shifting connected in-layer
nodes as needed. Returns `(updatedLayering, diff)`. -/
def assignLayersToNodesWithProperty (nodesWithLayerConstraint : Array NodeId)
    (layering : Array (Array NodeId)) : ElkM (Array (Array NodeId) × Int) := do
  let sorted ← sortByIntProp nodesWithLayerConstraint
    LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT 0
  let mut layering := layering
  let mut diff : Int := 0
  for node in sorted do
    let choice ← ElkM.getNodePropD node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT 0
    let currentLayer := choice - diff
    if currentLayer < (layering.size : Int) && currentLayer >= 0 then
      let curIdx := currentLayer.toNat
      layering ← shiftOtherNodes node curIdx layering true
      layering ← shiftOtherNodes node curIdx layering false
      layering := layering.modifyIn curIdx (·.push node)
    else if currentLayer == -1 then
      layering := #[#[node]] ++ layering
    else
      diff := diff + currentLayer - (layering.size : Int)
      layering := layering.push #[node]
  return (layering, diff)

/-- `assignLayersToNodesWithRC(nodesWithRC, layering, allNodes, diff)`: assigns nodes carrying
relative constraints to the layer of their referenced target(s). -/
def assignLayersToNodesWithRC (nodesWithRC : Array NodeId) (layering : Array (Array NodeId))
    (allNodes : Array NodeId) (diff : Int) : ElkM (Array (Array NodeId)) := do
  let layProp := LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT
  let layerValOf (n : NodeId) : ElkM Int := do
    if ← ElkM.hasNodeProp n layProp then
      ElkM.getNodePropD n layProp (-1)
    else
      ElkM.getNodePropD n LayeredOptions.LAYERING_LAYER_ID (-1)
  let mut layering := layering
  for node in nodesWithRC do
    let succName ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    let predName ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    let succNode ← match succName with
      | some name => getElkNode allNodes name
      | none => pure none
    let predNode ← match predName with
      | some name => getElkNode allNodes name
      | none => pure none
    match succNode, predNode with
    | some sn, some pn =>
      let chain ← getChainByAllNodes node allNodes
      let succVal ← layerValOf sn
      let predVal ← layerValOf pn
      let val := if succVal > predVal then succVal else predVal
      for n in chain do
        let oldVal ← ElkM.getNodePropD n LayeredOptions.LAYERING_LAYER_ID (-1)
        if oldVal != val then
          ElkM.setNodeProp n LayeredOptions.LAYERING_LAYER_ID val
          if val >= 0 && val < (layering.size : Int) then
            layering ← shiftOtherNodes n val.toNat layering true
            layering ← shiftOtherNodes n val.toNat layering false
        if oldVal >= 0 && oldVal < (layering.size : Int) then
          layering := layering.modifyIn oldVal.toNat (·.erase n)
        if val >= 0 && val < (layering.size : Int) then
          layering := layering.modifyIn val.toNat (·.push n)
    | _, _ =>
      let succVal ← match succNode with
        | some sn => layerValOf sn
        | none => pure (-1)
      let predVal ← match predNode with
        | some pn => layerValOf pn
        | none => pure (-1)
      let val := if succVal > predVal then succVal else predVal
      let targetLayer := val - diff
      ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_ID targetLayer
      if targetLayer >= 0 && targetLayer < (layering.size : Int) then
        let idx := targetLayer.toNat
        layering ← shiftOtherNodes node idx layering true
        layering ← shiftOtherNodes node idx layering false
        layering := layering.modifyIn idx (·.push node)
  return layering

/-- `calcLayerNodes(nodes)`: calculates the layers to which `nodes` belong. -/
def calcLayerNodes (nodes : Array NodeId) : ElkM (Array (Array NodeId)) := do
  let mut nodesWithoutC : Array NodeId := #[]
  let mut nodesWithLayerConstraint : Array NodeId := #[]
  let mut nodesWithRC : Array NodeId := #[]
  let mut nodesWithRCAndLC : Array NodeId := #[]
  for node in nodes do
    let hasLC ← ElkM.hasNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT
    let hasPred ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    let hasSucc ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    if hasLC && (hasPred || hasSucc) then
      nodesWithRCAndLC := nodesWithRCAndLC.push node
    else if hasLC then
      nodesWithLayerConstraint := nodesWithLayerConstraint.push node
    else if hasPred || hasSucc then
      nodesWithRC := nodesWithRC.push node
    else
      nodesWithoutC := nodesWithoutC.push node
  let (lc1, rc1, withoutC1) ← updateListsForLayerAssignment nodesWithRCAndLC nodes
    nodesWithLayerConstraint nodesWithRC nodesWithoutC
  nodesWithLayerConstraint := lc1
  nodesWithRC := rc1
  nodesWithoutC := withoutC1
  let (rc2, withoutC2) ← sortRCNodes nodesWithRC nodes nodesWithoutC
  nodesWithRC := rc2
  nodesWithoutC := withoutC2
  let layerNodes ← initialLayers nodesWithoutC
  let (layerNodes, diff) ← assignLayersToNodesWithProperty nodesWithLayerConstraint layerNodes
  assignLayersToNodesWithRC nodesWithRC layerNodes nodes diff

/-- `setCoordinateInLayoutDirection(layers, direction)`: sets `x` (horizontal/undefined) or `y`
(vertical) pseudo coordinates with `PSEUDO_POSITION_SPACING` between layers. -/
def setCoordinateInLayoutDirection (layers : Array (Array NodeId)) (direction : Direction) :
    ElkM Unit := do
  let mut position : Float := fl0p0
  let mut nextPosition : Float := fl0p0
  for nodesOfLayer in layers do
    for node in nodesOfLayer do
      match direction with
      | .undefined | .right =>
        ElkM.modifyNode node fun n => { n with x := position }
        let nd ← ElkM.getNode node
        if position + nd.width / fl2p0 >= nextPosition then
          nextPosition := nd.x + nd.width + flIntMax
      | .left =>
        ElkM.modifyNode node fun n => { n with x := position }
        let nd ← ElkM.getNode node
        if nd.x <= nextPosition then
          nextPosition := nd.x - flIntMax
      | .down =>
        ElkM.modifyNode node fun n => { n with y := position }
        let nd ← ElkM.getNode node
        if position + nd.height >= nextPosition then
          nextPosition := nd.y + nd.height + flIntMax
      | .up =>
        ElkM.modifyNode node fun n => { n with y := position }
        let nd ← ElkM.getNode node
        if nd.y <= nextPosition then
          nextPosition := nd.y - flIntMax
    position := nextPosition

/-- `setCoordinatesOrthogonalToLayoutDirection(nodesOfLayer, layerId, direction)`: ignores relative
constraints targeting other layers (`#1221`), orders the nodes of the layer according to position
and relative constraints, and writes `LayeredOptions.POSITION`. -/
def setCoordinatesOrthogonalToLayoutDirection (nodesOfLayer : Array NodeId) (layerId : Int)
    (direction : Direction) : ElkM Unit := do
  for node in nodesOfLayer do
    removeConstraintToOtherLayer node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF nodesOfLayer
    removeConstraintToOtherLayer node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF nodesOfLayer
  let allNodes := nodesOfLayer
  let mut nodesWithoutC : Array NodeId := #[]
  let mut nodesWithPCAndRC : Array NodeId := #[]
  let mut nodesWithPC : Array NodeId := #[]
  let mut nodesWithOneRC : Array NodeId := #[]
  let mut nodesWithBothRC : Array NodeId := #[]
  for node in nodesOfLayer do
    let hasPC ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT
    let hasPred ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    let hasSucc ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
    if hasPC && (hasPred || hasSucc) then
      nodesWithPCAndRC := nodesWithPCAndRC.push node
    else if hasPC then
      nodesWithPC := nodesWithPC.push node
    else if hasPred && hasSucc then
      nodesWithBothRC := nodesWithBothRC.push node
    else if hasPred || hasSucc then
      nodesWithOneRC := nodesWithOneRC.push node
    else
      nodesWithoutC := nodesWithoutC.push node
  nodesWithPC ← sortByIntProp nodesWithPC LayeredOptions.CROSSING_MINIMIZATION_POSITION_ID (-1)
  -- Each node should only have one relative constraint
  let mut idx := 0
  while idx < nodesWithBothRC.size do
    let node := nodesWithBothRC[idx]!
    let tOpt ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    removeNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
    if let some t := tOpt then
      if let some target ← getElkNode allNodes t then
        if ← ElkM.hasNodeProp target LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT then
          let posCosTarget ← ElkM.getNodePropD target
            LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
          ElkM.setNodeProp node LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT
            (posCosTarget - 1)
          nodesWithPCAndRC := nodesWithPCAndRC.push node
        else
          match (← ElkM.getNode node).identifier with
          | some id => ElkM.setNodeProp target LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF id
          | none => removeNodeProp target LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
          nodesWithOneRC := nodesWithOneRC.push node
          if !(← ElkM.hasNodeProp target LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF) then
            nodesWithoutC := nodesWithoutC.erase target
            nodesWithOneRC := nodesWithOneRC.push target
          else
            nodesWithOneRC := nodesWithOneRC.erase target
            nodesWithBothRC := insertAt nodesWithBothRC (idx + 1) target
    idx := idx + 1
  -- Propagate position constraints through relative constraints
  let (withoutC1, oneRC1, pc1) ← handleNodesWithPCAndRC allNodes nodesWithoutC nodesWithOneRC
    nodesWithPC nodesWithPCAndRC
  nodesWithoutC := withoutC1
  nodesWithOneRC := oneRC1
  nodesWithPC := pc1
  let (oneRC2, withoutC2) ← sortRCNodes nodesWithOneRC allNodes nodesWithoutC
  nodesWithOneRC := oneRC2
  nodesWithoutC := withoutC2
  let (pc2, withoutC3) ← sortNodesInLayer nodesWithPC nodesWithoutC direction
  nodesWithPC := pc2
  nodesWithoutC := withoutC3
  -- Insert nodes with one relative constraint
  for node in nodesWithOneRC do
    let (isPred, targetOpt) ←
      if ← ElkM.hasNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF then
        let t ← match ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF with
          | some id => getElkNode allNodes id
          | none => pure none
        pure (true, t)
      else
        let t ← match ← ElkM.getNodeProp node LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF with
          | some id => getElkNode allNodes id
          | none => pure none
        pure (false, t)
    if let some target := targetOpt then
      if !(← ElkM.hasNodeProp target LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT) then
        if let some pos := nodesWithoutC.findIdx? (· == target) then
          let insertIdx := if isPred then pos else pos + 1
          nodesWithoutC := insertAt nodesWithoutC insertIdx node
      else
        let val ← ElkM.getNodePropD target
          LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
        let value := if isPred then val - 1 else val + 1
        let nodeProp := if isPred then LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF
          else LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF
        ElkM.setNodeProp node LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT value
        removeNodeProp node nodeProp
        nodesWithPC := nodesWithPC.push node
  -- Sort and insert nodes with position choice constraints
  nodesWithPC ← sortByIntProp nodesWithPC
    LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
  for node in nodesWithPC do
    let pos ← ElkM.getNodePropD node LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT 0
    if pos < 0 then
      throw (IO.userError s!"java.lang.IndexOutOfBoundsException: Index: {pos}, Size: {nodesWithoutC.size}")
    if pos < (nodesWithoutC.size : Int) then
      let posNat := pos.toNat
      if pos > 0 then
        nodesWithoutC ← swapNodes nodesWithoutC posNat
      nodesWithoutC := insertAt nodesWithoutC posNat node
    else
      nodesWithoutC := nodesWithoutC.push node
  if nodesWithoutC.isEmpty then return
  match direction with
  | .undefined | .right | .left =>
    let mut yPos := (← ElkM.getNode nodesWithoutC[0]!).y
    for node in nodesWithoutC do
      let nd ← ElkM.getNode node
      ElkM.setNodeProp node LayeredOptions.POSITION ⟨nd.x, yPos⟩
      yPos := yPos + (nd.height + flIntMax)
  | .down | .up =>
    -- Matches Java 32-bit int evaluation of `2 * layerId * PSEUDO_POSITION_SPACING`
    let offset : Float := Float.ofInt (Int.wrap32 (Int.wrap32 (2 * layerId) * PSEUDO_POSITION_SPACING))
    let mut xPos := (← ElkM.getNode nodesWithoutC[0]!).x + offset
    for node in nodesWithoutC do
      let nd ← ElkM.getNode node
      ElkM.setNodeProp node LayeredOptions.POSITION ⟨xPos, nd.y⟩
      xPos := xPos + (nd.width + flIntMax)

/-- `setCoordinates(root)`: calculates layers and sets pseudo coordinates along and orthogonal to
the layout direction. -/
def setCoordinates (root : NodeId) : ElkM Unit := do
  let children := (← ElkM.getNode root).children
  let layers ← calcLayerNodes children
  let direction ← ElkM.getNodePropD root LayeredOptions.DIRECTION Direction.undefined
  setCoordinateInLayoutDirection layers direction
  let mut layerId : Int := 0
  for layer in layers do
    if !layer.isEmpty then
      setCoordinatesOrthogonalToLayoutDirection layer layerId direction
      layerId := layerId + 1

/-- `setInteractiveStrategies(parent)`: sets the (semi-)interactive strategies for crossing
minimization, layer assignment and cycle breaking, and disables model order strategies. -/
def setInteractiveStrategies (parent : NodeId) : ElkM Unit := do
  ElkM.setNodeProp parent LayeredOptions.CROSSING_MINIMIZATION_SEMI_INTERACTIVE true
  ElkM.setNodeProp parent LayeredOptions.LAYERING_STRATEGY LayeringStrategy.interactive
  ElkM.setNodeProp parent LayeredOptions.CYCLE_BREAKING_STRATEGY CycleBreakingStrategy.interactive
  ElkM.setNodeProp parent LayeredOptions.CONSIDER_MODEL_ORDER_STRATEGY OrderingStrategy.none
  ElkM.setNodeProp parent LayeredOptions.CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER false
  ElkM.setNodeProp parent LayeredOptions.CROSSING_MINIMIZATION_STRATEGY CrossingMinimizationStrategy.layerSweep

/-- `setInteractiveOptionsAndPseudoPositions(root)`: translates `LayerConstraint` (`FIRST`/`LAST`)
into `LayerChoiceConstraint` and sets pseudo positions and interactive strategies for a layered
graph (assuming layered is the default when `CoreOptions.ALGORITHM` is unset). -/
def setInteractiveOptionsAndPseudoPositions (root : NodeId) : ElkM Unit := do
  let children := (← ElkM.getNode root).children
  if children.isEmpty then return
  let algorithm := (← ElkM.getNode root).props.get CoreOptions.ALGORITHM
  let isLayered := match algorithm with
    | none => true
    | some alg => LayeredOptions.ALGORITHM_ID.endsWith alg
  if !isLayered then return
  for node in children do
    if ← ElkM.hasNodeProp node LayeredOptions.LAYERING_LAYER_CONSTRAINT then
      let constraint ← ElkM.getNodePropD node LayeredOptions.LAYERING_LAYER_CONSTRAINT LayerConstraint.none
      ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_CONSTRAINT LayerConstraint.none
      match constraint with
      | .first =>
        if !(← ElkM.hasNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT) then
          ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT (0 : Int)
      | .last =>
        if !(← ElkM.hasNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT) then
          ElkM.setNodeProp node LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT LAST_LAYER_INDEX
      | _ => pure ()
    setCoordinates root
    setInteractiveStrategies root

/-- `InteractiveLayeredGraphVisitor.visit(element)` (`IGraphElementVisitor`: nodes only). -/
def visit : ElementId → ElkM Unit
  | .node root => setInteractiveOptionsAndPseudoPositions root
  | _ => pure ()

/-- The visitor (`IGraphElementVisitor`). -/
def visitor : GraphElementVisitor :=
  GraphElementVisitor.ofFn visit

end InteractiveLayeredGraphVisitor

end Elk.Alg.Layered
