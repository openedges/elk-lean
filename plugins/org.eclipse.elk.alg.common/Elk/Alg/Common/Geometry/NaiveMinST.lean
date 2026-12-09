import Std.Data.HashMap
import Elk.Core.Util.Sort
import Elk.Alg.Common.Geometry.ICostFunction
import Elk.Alg.Common.Geometry.Tree
/-!
# `org.eclipse.elk.alg.common.NaiveMinST`

Simple minimum spanning tree calculation (elk-rs `naive_min_st.rs`): expects a
list of edges that are pairs of vertices, a cost function for these edges and a
root vertex to start the spanning tree.

Precondition: the edge list `E` represents a connected graph `(V, E)` and
`root ∈ V`. Postcondition: the returned tree connects all vertices in `V` once.

## Order
Java copies the input `Set<TEdge>` into a list (the set's iteration order: callers pass
`JavaHashSet.toArray`) and sorts it by cost with `Double.compareTo` (stable TimSort; any stable sort
gives the same result for this total order, NaN last). The `HashMap<TEdge, Double>` of weights only
caches `cost(edge)` (the edges of a set never match each other as keys), so its order is not
observable. An edge whose weight is NaN is never taken (`weight <= minWeight` with
`minWeight = +∞` is false). SVG debug output is not ported (TODO(debug)).

## Tree nodes
`treeNodes` is a `HashMap<KVector, Tree<KVector>>` keyed by the vertex *objects*: the root and the
endpoints of the edges taken so far. Its lookups follow Java's key test (`KVectorObj`): an endpoint
is in the tree if it is the same object as a key (`TEdge.uId`/`vId`, the root's `id`), also with a
NaN coordinate, or a different object with `equals` coordinates and the same hash code (so `-0.0`
and `0.0` differ). A new subtree is appended to the children of the tree node of the matching key
(`treeNodes.get(nodeInTree)`), found through its path of child indices.
-/
namespace Elk.Alg.Common

open Elk.Core.Util Elk.Core.Math

namespace NaiveMinST

/-- `NaiveMinST.createSpanningTree(tEdges, root, costFunction, debugOutputFile)` with object
identities (`root` and the edges' `uId`/`vId`): Prim-style growth over the edges sorted by
ascending cost; each step takes the first edge (in sorted order) with exactly one endpoint in the
tree. The debug output file is ignored. -/
def createSpanningTreeObj (tEdges : Array TEdge) (root : KVectorObj) (costFunction : ICostFunction)
    (_debugOutputFile : Option String := none) : Tree KVectorObj := Id.run do
  let weighted : Array (TEdge × Float) := tEdges.map fun e => (e, costFunction e)
  let sorted := stableSort weighted fun e1 e2 => Float.compareJava e1.2 e2.2
  let mut edges : Array (TEdge × Float) := sorted

  let mut minST : Tree KVectorObj := Tree.new root
  -- `treeNodes`: key object ↦ path of child indices of its subtree in `minST`
  let mut treeNodes : Std.HashMap KVectorObj (List Nat) := Std.HashMap.emptyWithCapacity
  treeNodes := treeNodes.insert root []

  while !edges.isEmpty do
    let mut next : Option (Nat × KVectorObj × List Nat) := none
    let mut idx := 0
    for (edge, weight) in edges do
      if weight <= Float.posInf then
        let u := edge.uObj
        let v := edge.vObj
        if let some path := treeNodes.get? u then
          if !treeNodes.contains v then
            next := some (idx, v, path)
            break
        if let some path := treeNodes.get? v then
          if !treeNodes.contains u then
            next := some (idx, u, path)
            break
      idx := idx + 1
    let some (edgeIndex, nextNode, parentPath) := next | break
    let childIndex := ((minST.getAt? parentPath).map (·.children.size)).getD 0
    minST := minST.modifyAt parentPath fun t => { t with children := t.children.push (Tree.new nextNode) }
    treeNodes := treeNodes.insert nextNode (parentPath ++ [childIndex])
    edges := edges.eraseIdxIfInBounds edgeIndex
  return minST

/-- `NaiveMinST.createSpanningTree(tEdges, root, costFunction, debugOutputFile)` with a `root` object
that is none of the endpoints (`createSpanningTreeObj`, the tree of the values). -/
def createSpanningTree (tEdges : Array TEdge) (root : KVector) (costFunction : ICostFunction)
    (debugOutputFile : Option String := none) : Tree KVector :=
  (createSpanningTreeObj tEdges ⟨root, 0⟩ costFunction debugOutputFile).map (·.v)

/-- `createSpanningTree(tEdges, root, costFunction)` without debug output. -/
@[inline] def createSpanningTreeWithoutDebug (tEdges : Array TEdge) (root : KVector)
    (costFunction : ICostFunction) : Tree KVector :=
  createSpanningTree tEdges root costFunction none

end NaiveMinST

end Elk.Alg.Common
