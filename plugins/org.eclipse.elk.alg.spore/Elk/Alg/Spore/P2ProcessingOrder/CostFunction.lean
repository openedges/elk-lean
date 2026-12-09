import Std.Data.HashMap
import Elk.Core.Math.ElkMath
import Elk.Alg.Common.Geometry.ICostFunction
import Elk.Alg.Common.Utils.Utils
import Elk.Alg.Spore.Graph.Graph
/-!
# `GraphCostFunction` / `InvertedCostFunction`

Port of `p2processingorder/cost_function.rs` (elk-rs): the `ICostFunction` selected by
`Graph.costFunction` (Java: the `SpanningTreeCostFunction` lambdas of `MinSTPhase`/`Graph`), and
the negating wrapper used by `MaxSTPhase`.

The nodes of an edge are looked up like Java's `nodeMap.get(e.u)` (`ElkGraphImporter.nodeMap`, a
`HashMap<KVector, …>` of the vertices' `originalVertex` objects): by the identity of the endpoint
object (`TEdge.uId`/`vId`, `Graph.vertexIndexMap`), also when a coordinate is NaN, or by Java's
key test for a different object. `MINIMUM_ROOT_DISTANCE` uses the preferred root's `vertex` (not
`originalVertex`), `CIRCLE_UNDERLAP` measures the distance to the rectangle's top-left *position*
(not its center), and every cost that needs a node falls back to the center distance when a vertex
is unknown (Java: `NullPointerException`; the endpoints of the graph's edges are always vertices).

Without a preferred root (`FIXED` with an identifier no node has, `CENTER_NODE` when no vertex is
at a distance below `+∞` from the centre, for example with NaN centres) Java's `MINIMUM_ROOT_DISTANCE`
lambda throws a `NullPointerException` reading `graph.preferredRoot.vertex` for the first edge that
`NaiveMinST` weighs; the spanning tree phases check this first (`throwsWithoutRoot`).
-/
namespace Elk.Alg.Spore.P2ProcessingOrder

open Elk.Core.Util Elk.Core.Math Elk.Alg.Common Elk.Alg.Common.Spore Elk.Alg.Common.Utils
open Elk.Alg.Spore.Graph Elk.Alg.Spore.Options

namespace GraphCostFunction

/-- `GraphCostFunction::new(graph)` and `cost(edge)`: the cost function of `graph.costFunction`. -/
def new (graph : Graph) : ICostFunction :=
  let indices := graph.vertexIndexMap
  let vertices := graph.vertices
  let nodeOf (v : KVectorObj) : Option Node := (indices.get? v).bind (vertices[·]?)
  let preferredRoot : Option KVector := graph.preferredRoot.map (·.vertex)
  let costFunction := graph.costFunction
  fun edge =>
    match costFunction with
    | .centerDistance => edge.u.distance edge.v
    | .minimumRootDistance =>
      match preferredRoot with
      | none => edge.u.distance edge.v
      | some root => javaMin (edge.u.distance root) (edge.v.distance root)
    | .circleUnderlap =>
      match nodeOf edge.uObj, nodeOf edge.vObj with
      | some n1, some n2 =>
        edge.u.distance edge.v - edge.u.distance n1.rect.position - edge.v.distance n2.rect.position
      | _, _ => edge.u.distance edge.v
    | .rectangleUnderlap =>
      match nodeOf edge.uObj, nodeOf edge.vObj with
      | some n1, some n2 => n1.underlap n2
      | _, _ => edge.u.distance edge.v
    | .invertedOverlap =>
      match nodeOf edge.uObj, nodeOf edge.vObj with
      | some n1, some n2 =>
        let dist := ElkMath.shortestDistance n1.rect n2.rect
        let s := n2.rect.center.distance n1.rect.center
        (if dist >= 0.0 then dist else -(Utils.overlap n1.rect n2.rect - 1.0) * s)
      | _, _ => edge.u.distance edge.v

/-- Whether Java's `MINIMUM_ROOT_DISTANCE` lambda of `ElkGraphImporter` throws (`preferredRootNull`)
in `NaiveMinST.createSpanningTree`: the graph has no preferred root and an edge to weigh. -/
def throwsWithoutRoot (graph : Graph) : Bool :=
  graph.costFunction == .minimumRootDistance && graph.preferredRoot.isNone &&
    (graph.tEdges.map (·.size)).getD 0 > 0

/-- Java's `NullPointerException` of the `MINIMUM_ROOT_DISTANCE` lambda (`graph.preferredRoot.vertex`
without a preferred root). -/
def preferredRootNull : IO.Error :=
  IO.userError ("java.lang.NullPointerException: Cannot read field \"vertex\" because " ++
    "\"this.graph.preferredRoot\" is null")

end GraphCostFunction

namespace InvertedCostFunction

/-- `InvertedCostFunction::new(inner)` and `cost(edge)`: `-inner.cost(edge)`. -/
def new (inner : ICostFunction) : ICostFunction := fun edge => -(inner edge)

end InvertedCostFunction

end Elk.Alg.Spore.P2ProcessingOrder
