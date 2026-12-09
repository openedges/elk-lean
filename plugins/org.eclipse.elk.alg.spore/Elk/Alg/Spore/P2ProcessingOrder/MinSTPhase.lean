import Elk.Alg.Common.Geometry.NaiveMinST
import Elk.Alg.Spore.SporePhases
import Elk.Alg.Spore.P2ProcessingOrder.CostFunction
/-!
# `org.eclipse.elk.alg.spore.p2processingorder.MinSTPhase`

Port of `p2processingorder/min_st_phase.rs` (elk-rs) and `MinSTPhase.java`: finds a minimum
spanning tree for the edges of the graph with the root `Graph.preferredRoot` (default: the first
vertex), using `NaiveMinST` with the `GraphCostFunction`, and converts it to a `Tree Node`
(`convertTree`, also used by `MaxSTPhase`).

Order: the input edges are `Graph.tEdges` in Java `HashSet` iteration order (`JavaHashSet`), which
decides the spanning tree when edge costs tie (see `NaiveMinST`); elk-rs iterated a `std` set in
random order. The SVG debug output is not ported (TODO(debug)).

Identity: the root is the preferred root's `originalVertex` object and the edges' endpoints are the
vertices' `originalVertex` objects (`Node.id`, `TEdge.uId`/`vId`); `convert` looks the tree's vectors
up in Java's `HashMap<KVector, Node>` of these objects (`Graph.vertexIndexMap`), so a vertex is found
by identity also when a coordinate is NaN.
-/
namespace Elk.Alg.Spore.P2ProcessingOrder

open Elk.Core.Alg Elk.Core.Util Elk.Core.Math Elk.Alg.Common Elk.Alg.Common.Spore
open Elk.Alg.Spore.Graph

namespace MinSTPhase

/-- `addNode(s, t)`: adds, below `root`, the node trees of the children of `tTree` whose vertex is
known (`nodeMap`: key object ↦ vertex index; unknown children and their subtrees are skipped, Java
would put a `null` node there, which the endpoints of the graph's edges never are). -/
def addNode (vertices : Array Node) (nodeMap : Std.HashMap KVectorObj Nat) (root : Tree Node)
    (tTree : Tree KVectorObj) : Tree Node := Id.run do
  let mut root := root
  for _h : child in tTree.children do
    if let some node := (nodeMap.get? child.node).bind (vertices[·]?) then
      let subtree := addNode vertices nodeMap (Tree.new node) child
      root := { root with children := root.children.push subtree }
  return root
termination_by tTree
decreasing_by exact Tree.sizeOf_lt_of_mem ‹_›

/-- `convert(tTree, graph)`: converts a tree of vector objects to a tree of the graph's nodes (looked
up in the `HashMap<KVector, Node>` of the vertices' `originalVertex` objects); the tree is `None` when
the root vertex is unknown (Java: a root `Tree` with a `null` node and, as no endpoint matches the
root then, no children; `ShrinkTreeCompactionPhase` then throws Java's `NullPointerException`). -/
def convertTree (tTree : Tree KVectorObj) (g : Graph) : Graph :=
  let nodeMap := g.vertexIndexMap
  match (nodeMap.get? tTree.node).bind (g.vertices[·]?) with
  | none => { g with tree := none }
  | some rootNode => { g with tree := some (addNode g.vertices nodeMap (Tree.new rootNode) tTree) }

/-- `process(graph, progressMonitor)`: the minimum spanning tree phase. -/
def process (_graph : Unit) (monitor : ProgressMonitor) : SporeM Unit := do
  let _ ← monitor.begin "Minimum spanning tree construction" 1.0
  -- Java's `NullPointerException` of `MINIMUM_ROOT_DISTANCE` without a preferred root
  if ← modifyGet fun g => (GraphCostFunction.throwsWithoutRoot g, g) then
    throw GraphCostFunction.preferredRootNull
  modify fun g =>
    match g.vertices[0]? with
    | none => g
    | some first =>
      let root := (g.preferredRoot.getD first).originalVertexObj
      match g.tEdges with
      | none => g
      | some edges =>
        let tree := NaiveMinST.createSpanningTreeObj edges.toArray root (GraphCostFunction.new g)
        convertTree tree g
  monitor.done

/-- The `MinSTPhase` phase (no intermediate processors). -/
def phase : SporePhase :=
  { name := "MinSTPhase", process := process, getLayoutProcessorConfiguration := fun _ => noProcessors }

end MinSTPhase

end Elk.Alg.Spore.P2ProcessingOrder
