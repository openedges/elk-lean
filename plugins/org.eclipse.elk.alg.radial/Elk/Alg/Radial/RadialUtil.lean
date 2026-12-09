import Std.Data.HashMap
import Std.Data.HashSet
import Elk.Graph
import Elk.Core.Math
import Elk.Core.Options
import Elk.Core.Util.Java
import Elk.Alg.Radial.InternalProperties
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.radial.RadialUtil`

Port of `radial_util.rs` (elk-rs): tree helpers of the radial algorithm (successors of a node,
the root of a graph, leaf counts, level-wise traversal, node centering and the polar comparison).

The graph reading helpers come in a pure form over the `ElkGraph` arena (`...Pure`, used by the
hot loops) and as `ElkM` wrappers. Edge order everywhere is `ElkGraphUtil.allOutgoingEdges`
(node edges, then the edges of its ports in port order).

Cycles and depth (agent RAD): Java's recursions over the successors (`getNumberOfLeaves`,
`AnnulusWedgeByNodeSpace.calculateWedgeSpace`, `PolarCoordinateSorter.setIDForNodes`, ...) and over
the tree parents (`findRootOfNode`) have no visited set, so a cycle that they reach makes them
recurse until the thread stack overflows: `java.lang.StackOverflowError` (no message,
`stackOverflow`). `RadialLayoutProvider` only checks that some node has no incoming edge, so a
cycle below that root gets this far. The Lean walks are iterative (an explicit stack instead of
the native one, so neither a cycle nor a deep tree can abort the process) and throw Java's error
when the walk reaches a node again that is on its current path, the point from which Java's
recursion repeats itself. Trees too deep for Java's thread stack (a JVM setting: a chain of 8,000
nodes is laid out, one of 10,000 overflows with the default stack) are laid out.

`get_number_of_leaves` and the tree caches are one depth-first walk (`treeCachesPure`) with
`Std.HashMap` caches keyed by `NodeId`; Java recomputes a subtree each time it meets it (the
values are identical, every subtree of a DAG gives the same value each time).
-/

namespace Elk.Alg.Radial

open Elk.Graph Elk.Core.Math Elk.Core.Options Elk.Core.Util

namespace RadialUtil

/-- `RadialUtil::TWO_PI`. -/
def TWO_PI : Float := 2.0 * Float.pi
/-- `RadialUtil::EPSILON`. -/
def EPSILON : Float := 1e-10

/-- Java's `java.lang.StackOverflowError` (no message): a recursion of the radial algorithm meets
a node again that is on its current path (see the module docstring). -/
def stackOverflow : String := "java.lang.StackOverflowError"

/-- Throws `java.lang.StackOverflowError`. -/
def throwStackOverflow {α : Type} : ElkM α := throw (IO.userError stackOverflow)

/-- Guava `DoubleMath.fuzzyCompare(a, b, epsilon)` as `RadialUtil.java` calls it (equal infinities
compare equal, a NaN is larger than any number). -/
def fuzzyCompare (a b epsilon : Float) : Ordering :=
  match DoubleMath.fuzzyCompare a b epsilon with
  | 0 => .eq
  | 1 => .gt
  | _ => .lt

/-- Guava `DoubleMath.fuzzyEquals(a, b, epsilon)` as `RadialUtil.java` calls it. -/
def fuzzyEquals (a b epsilon : Float) : Bool := DoubleMath.fuzzyEquals a b epsilon

/-- `get_successors` / `get_successor_set` on the arena: the targets (nodes) of the outgoing
edges of `node` whose first source is not a port and whose target is not a child of `node`;
`dedup` keeps only the first occurrence of each target (`get_successor_set`). -/
def successorsPure (g : ElkGraph) (node : NodeId) (dedup : Bool := false) : Array NodeId := Id.run do
  let childSet : Std.HashSet NodeId := (g.node node).children.foldl (·.insert ·) {}
  let mut successors : Array NodeId := #[]
  let mut seen : Std.HashSet NodeId := {}
  for e in ElkGraphUtil.allOutgoingEdges g node do
    let edge := g.edge e
    if let some (ConnectableId.port _) := edge.sources[0]? then continue
    let some targetShape := edge.targets[0]? | continue
    let some target := ElkGraphUtil.connectableShapeToNode g targetShape | continue
    if childSet.isEmpty || !childSet.contains target then
      if dedup then
        if !seen.contains target then
          seen := seen.insert target
          successors := successors.push target
      else
        successors := successors.push target
  return successors

/-- `RadialUtil::get_successors(node)`. -/
def getSuccessors (node : NodeId) : ElkM (Array NodeId) :=
  ElkM.withGraph fun g => successorsPure g node

/-- `RadialUtil::get_successor_set(node)`. -/
def getSuccessorSet (node : NodeId) : ElkM (Array NodeId) :=
  ElkM.withGraph fun g => successorsPure g node true

/-- `find_root(graph)` on the arena: the first child without incoming edges. -/
def findRootPure (g : ElkGraph) (graph : NodeId) : Option NodeId :=
  (g.node graph).children.find? fun child => (ElkGraphUtil.allIncomingEdges g child).isEmpty

/-- `RadialUtil::find_root(graph)`. -/
def findRoot (graph : NodeId) : ElkM (Option NodeId) :=
  ElkM.withGraph fun g => findRootPure g graph

/-- `RadialUtil::root_from_graph(graph)`: the `ROOT_NODE` of the graph if it is still a child,
otherwise `find_root`. -/
def rootFromGraph (graph : NodeId) : RadialM (Option NodeId) := do
  match ← InternalProperties.rootNode graph with
  | some root =>
    if (← ElkM.getNode graph).children.contains root then return some root
    findRoot graph
  | none => findRoot graph

/-- `get_tree_parent(node)` on the arena: the node of the first source of the first incoming edge. -/
def treeParentPure (g : ElkGraph) (node : NodeId) : Option NodeId := do
  let e ← (ElkGraphUtil.allIncomingEdges g node)[0]?
  let source ← (g.edge e).sources[0]?
  ElkGraphUtil.connectableShapeToNode g source

/-- `RadialUtil::get_tree_parent(node)`. -/
def getTreeParent (node : NodeId) : ElkM (Option NodeId) :=
  ElkM.withGraph fun g => treeParentPure g node

/-- `RadialUtil.findRootOfNode(node)`: follows the tree parents up to a node without incoming
edges; `none` when the walk meets a node again (Java recurses until the stack overflows). -/
def findRootOfNodePure (g : ElkGraph) (node : NodeId) : Option NodeId := Id.run do
  let mut current := node
  let mut seen : Std.HashSet NodeId := ({} : Std.HashSet NodeId).insert node
  repeat
    match treeParentPure g current with
    | none => return some current
    | some parent =>
      if seen.contains parent then return none
      seen := seen.insert parent
      current := parent
  return none

/-- `RadialUtil.findRootOfNode(node)`; a cycle of tree parents is Java's
`java.lang.StackOverflowError`. -/
def findRootOfNode (node : NodeId) : ElkM NodeId := do
  match ← ElkM.withGraph fun g => findRootOfNodePure g node with
  | some root => return root
  | none => throwStackOverflow

/-- The successors (`successorsPure`) and the leaf counts (`getNumberOfLeaves`) of every node below
a root, and the nodes in depth-first post-order. -/
structure TreeCaches where
  /-- `getSuccessors(node)` of every node below the root (and of the root). -/
  successors : Std.HashMap NodeId (Array NodeId) := {}
  /-- `getNumberOfLeaves(node)`: 1 for a node without successors, else the sum over the
  successors (a successor listed twice counts twice). -/
  leaves : Std.HashMap NodeId Float := {}
  /-- The nodes below the root and the root, each after all of its successors. -/
  postOrder : Array NodeId := #[]

/-- A frame of the walk of `treeCachesPure`: the node, its successors, the next successor and
the leaf count so far. -/
private structure CacheFrame where
  node : NodeId
  successors : Array NodeId
  next : Nat := 0
  leaves : Float := 0.0
  deriving Inhabited

/-- `RadialUtil.build_tree_caches(root)` as one iterative depth-first walk over the successors
(`TreeCaches`); `none` when a successor is on the current path, i.e. when Java's recursions over
the successors (`getNumberOfLeaves`, `AnnulusWedgeByNodeSpace.calculateWedgeSpace`) do not end.
A node on the current path has the leaf count `-1` (finished counts are `≥ 1`), so one map tells
finished nodes from the nodes on the path. -/
def treeCachesPure (g : ElkGraph) (root : NodeId) : Option TreeCaches := Id.run do
  let mut successors : Std.HashMap NodeId (Array NodeId) := {}
  let mut leaves : Std.HashMap NodeId Float := ({} : Std.HashMap NodeId Float).insert root (-1.0)
  let mut postOrder : Array NodeId := #[]
  let mut stack : Array CacheFrame := #[{ node := root, successors := successorsPure g root }]
  while !stack.isEmpty do
    let top := stack.back!
    if h : top.next < top.successors.size then
      let s := top.successors[top.next]
      match leaves.get? s with
      | some count =>
        if count < 0.0 then return none
        stack := stack.set! (stack.size - 1) { top with next := top.next + 1, leaves := top.leaves + count }
      | none =>
        leaves := leaves.insert s (-1.0)
        stack := stack.push { node := s, successors := successorsPure g s }
    else
      stack := stack.pop
      let count := if top.successors.isEmpty then 1.0 else top.leaves
      successors := successors.insert top.node top.successors
      leaves := leaves.insert top.node count
      postOrder := postOrder.push top.node
      if !stack.isEmpty then
        let parent := stack.back!
        stack := stack.set! (stack.size - 1)
          { parent with next := parent.next + 1, leaves := parent.leaves + count }
  return some { successors, leaves, postOrder }

/-- `treeCachesPure` in `ElkM`; a cycle below `root` is Java's `java.lang.StackOverflowError`. -/
def getTreeCaches (root : NodeId) : ElkM TreeCaches := do
  match ← ElkM.withGraph fun g => treeCachesPure g root with
  | some caches => return caches
  | none => throwStackOverflow

/-- `RadialUtil.getNumberOfLeaves(node)`; a cycle below `node` is Java's
`java.lang.StackOverflowError`. -/
def getNumberOfLeaves (node : NodeId) : ElkM Float := do
  return ((← getTreeCaches node).leaves.get? node).getD 1.0

/-- `RadialUtil::build_tree_caches(root)`: the successor cache and the leaf count cache of the
whole tree below `root` (`java.lang.StackOverflowError` for a cycle). -/
def buildTreeCaches (root : NodeId) : ElkM (Std.HashMap NodeId (Array NodeId) × Std.HashMap NodeId Float) := do
  let caches ← getTreeCaches root
  return (caches.successors, caches.leaves)

/-- `polar_arc(node, radial_offset, node_offset_y)`: the polar angle of the `POSITION` property
(`(0, 0)` if unset), shifted by `radial_offset`. -/
def polarArc (node : ElkNode) (radialOffset nodeOffsetY : Float) : Float :=
  let position := (node.props.get CoreOptions.POSITION).getD ⟨0.0, 0.0⟩
  let xPos := position.x
  let yPos := position.y + nodeOffsetY
  let arc := javaAtan2 yPos xPos
  let arc := if arc < 0.0 then arc + TWO_PI else arc
  let arc := arc + radialOffset
  if arc > TWO_PI then arc - TWO_PI else arc

/-- `RadialUtil::compare_polar(node1, node2, radial_offset, node_offset_y)`. -/
def comparePolar (node1 node2 : NodeId) (radialOffset nodeOffsetY : Float) : ElkM Ordering := do
  let n1 ← ElkM.getNode node1
  let n2 ← ElkM.getNode node2
  return fuzzyCompare (polarArc n1 radialOffset nodeOffsetY) (polarArc n2 radialOffset nodeOffsetY) EPSILON

/-- `RadialUtil.findLargestNodeInGraph(graph)`: the largest diagonal of a descendant node. Java
recurses into the children; every diagonal is `≥ +0` or `NaN` and `Math.max` keeps a `NaN`, so the
maximum over the descendants in any order is the same value (an explicit stack instead of the
recursion, so a deep hierarchy does not use the native stack). -/
def largestNodePure (g : ElkGraph) (graph : NodeId) : Float := Id.run do
  let mut largest := 0.0
  let mut stack : Array NodeId := #[graph]
  while !stack.isEmpty do
    let current := stack.back!
    stack := stack.pop
    for child in (g.node current).children do
      let n := g.node child
      largest := javaMax (Float.sqrt (n.width * n.width + n.height * n.height)) largest
      stack := stack.push child
  return largest

/-- `RadialUtil::find_largest_node_in_graph(graph)`. -/
def findLargestNodeInGraph (graph : NodeId) : ElkM Float :=
  ElkM.withGraph fun g => largestNodePure g graph

/-- `RadialUtil::get_next_level_nodes(nodes)`: the concatenated successors. -/
def nextLevelNodesPure (g : ElkGraph) (nodes : Array NodeId) : Array NodeId :=
  nodes.foldl (fun acc node => acc ++ successorsPure g node) #[]

/-- `RadialUtil::get_next_level_nodes(nodes)`. -/
def getNextLevelNodes (nodes : Array NodeId) : ElkM (Array NodeId) :=
  ElkM.withGraph fun g => nextLevelNodesPure g nodes

/-- `RadialUtil::get_next_level_nodes_cached(nodes, cache)`. -/
def getNextLevelNodesCached (nodes : Array NodeId) (cache : Std.HashMap NodeId (Array NodeId)) :
    Array NodeId :=
  nodes.foldl (fun acc node => acc ++ (cache.get? node).getD #[]) #[]

/-- `RadialUtil::get_next_level_node_set(nodes)`: the successors without duplicates. -/
def getNextLevelNodeSet (nodes : Array NodeId) : ElkM (Array NodeId) := do
  let g ← get
  let mut successors : Array NodeId := #[]
  let mut seen : Std.HashSet NodeId := {}
  for node in nodes do
    for next in successorsPure g node true do
      if !seen.contains next then
        seen := seen.insert next
        successors := successors.push next
  return successors

/-- `RadialUtil::get_last_level_nodes(nodes)`: the tree parents. -/
def getLastLevelNodes (nodes : Array NodeId) : ElkM (Array NodeId) :=
  ElkM.withGraph fun g => nodes.filterMap (treeParentPure g)

/-- `RadialUtil::center_nodes_on_radi(node, x_pos, y_pos)`. -/
def centerNodesOnRadi (node : NodeId) (xPos yPos : Float) : ElkM Unit :=
  ElkM.modifyNode node fun n => { n with x := xPos - n.width / fl2p0, y := yPos - n.height / fl2p0 }

/-- `RadialUtil::shift_closest_edge_to_radi(node, x_pos, y_pos)`. -/
def shiftClosestEdgeToRadi (node : NodeId) (xPos yPos : Float) : ElkM Unit :=
  ElkM.modifyNode node fun n =>
    let w := n.width
    let h := n.height
    if fuzzyEquals xPos fl0p0 EPSILON && fuzzyEquals yPos fl0p0 EPSILON then
      { n with x := xPos - w / fl2p0, y := yPos - h / fl2p0 }
    else if xPos < fl0p0 then
      if yPos < fl0p0 then { n with x := xPos - w, y := yPos }
      else { n with x := xPos - w, y := yPos + h }
    else if yPos < fl0p0 then { n with x := xPos, y := yPos }
    else { n with x := xPos, y := yPos + h }

end RadialUtil

end Elk.Alg.Radial
