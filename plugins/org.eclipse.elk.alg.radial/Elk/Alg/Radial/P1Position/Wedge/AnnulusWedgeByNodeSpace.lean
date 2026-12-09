import Std.Data.HashMap
import Elk.Graph
import Elk.Core.Util.Java
import Elk.Alg.Radial.RadialUtil
import Elk.Alg.Radial.P1Position.Wedge.IAnnulusWedgeCriteria
/-!
# `org.eclipse.elk.alg.radial.p1position.wedge.AnnulusWedgeByNodeSpace`

Port of `annulus_wedge_by_node_space.rs` (elk-rs): the wedge space of a node is the maximum of
its own diagonal and the sum of the wedge spaces of its successors.

Java recurses over the successors without a visited set (a cycle below the node is its
`java.lang.StackOverflowError`); here the values come from one walk of the tree caches
(`RadialUtil.getTreeCaches`, which throws that error for a cycle) in post-order.
-/
namespace Elk.Alg.Radial.P1Position.Wedge

open Elk.Graph Elk.Core.Util

namespace AnnulusWedgeByNodeSpace

/-- `calculateWedgeSpace` of every node of `caches`, computed in post-order (every successor
before its predecessor): `Math.max(childSpace, nodeSize)` with `childSpace` the sum of the
successors' values left to right from `0` (a successor listed twice counts twice) and `nodeSize`
`Math.sqrt(height * height + width * width)`, as Java's recursion computes it. -/
def wedgeSpacesPure (g : ElkGraph) (caches : RadialUtil.TreeCaches) : Std.HashMap NodeId Float :=
  caches.postOrder.foldl (init := {}) fun spaces node =>
    let n := g.node node
    let nodeSize := Float.sqrt (n.height * n.height + n.width * n.width)
    let successors := (caches.successors.get? node).getD #[]
    let childSpace := successors.foldl (fun acc child => acc + (spaces.get? child).getD 0.0) 0.0
    spaces.insert node (javaMax childSpace nodeSize)

/-- `calculateWedgeSpace(node)`; a cycle below `node` is Java's `java.lang.StackOverflowError`. -/
def calculateWedgeSpace (node : NodeId) : ElkM Float := do
  let caches ← RadialUtil.getTreeCaches node
  let spaces ← ElkM.withGraph fun g => wedgeSpacesPure g caches
  return (spaces.get? node).getD 0.0

/-- The `IAnnulusWedgeCriteria` of this class. -/
def criteria : IAnnulusWedgeCriteria := { calculateWedgeSpace := calculateWedgeSpace }

end AnnulusWedgeByNodeSpace

end Elk.Alg.Radial.P1Position.Wedge
