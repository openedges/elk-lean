import Elk.Core.Math.KVectorObj
/-!
# `org.eclipse.elk.alg.common.TEdge`

An undirected edge modeled as two vectors (`TEdge.java`, elk-rs `t_edge.rs`).

Equality is unordered: `(u, v) == (v, u)`, each endpoint compared with `Objects.equals` (the same
`KVector` object, or `KVector.equals`: `==` on both coordinates). The Java `hashCode()` is
`u.hashCode() + v.hashCode()` (order independent, `int` wrap); ELK keeps the edges in
`HashSet<TEdge>`s whose iteration order is a function of these hashes, reproduced with
`Elk.Core.Util.JavaHashSet` (elk-rs used `std` hash sets with a random iteration order).

Object identity: `uId`/`vId` stand in for the identity of the endpoint objects (`KVectorObj`; `0`
= an object no other endpoint is identical to). The edges of SPOrE carry the identity of the
vertices' `originalVertex` objects, so that an endpoint with a NaN coordinate is still the same
object, as in Java (`NaiveMinST`, the cost functions and `BowyerWatsonTriangulation` look endpoints
up by identity).
-/
namespace Elk.Alg.Common

open Elk.Core.Util Elk.Core.Math

/-- `org.eclipse.elk.alg.common.TEdge` (Rust `TEdge`). -/
structure TEdge where
  /-- Vertex u. -/
  u : KVector
  /-- Vertex v. -/
  v : KVector
  /-- Identity of the `u` object (`KVectorObj.id`; `0`: shared with no other endpoint). -/
  uId : Nat := 0
  /-- Identity of the `v` object (`KVectorObj.id`; `0`: shared with no other endpoint). -/
  vId : Nat := 0
  deriving Repr, Inhabited

namespace TEdge

/-- `new TEdge(u, v)` of two objects that are identical to no other endpoint. -/
@[inline] def new (u v : KVector) : TEdge := { u, v }

/-- `new TEdge(u, v)` of two `KVector` objects with their identities. -/
@[inline] def newObj (u v : KVectorObj) : TEdge := { u := u.v, v := v.v, uId := u.id, vId := v.id }

/-- The `u` object. -/
@[inline] def uObj (e : TEdge) : KVectorObj := ⟨e.u, e.uId⟩

/-- The `v` object. -/
@[inline] def vObj (e : TEdge) : KVectorObj := ⟨e.v, e.vId⟩

/-- Java `equals`: unordered endpoint equality, each endpoint with `Objects.equals` (identity or
`KVector ==`). -/
instance : BEq TEdge :=
  ⟨fun a b =>
    (KVectorObj.objectsEquals a.u a.uId b.u b.uId && KVectorObj.objectsEquals a.v a.vId b.v b.vId)
      || (KVectorObj.objectsEquals a.u a.uId b.v b.vId && KVectorObj.objectsEquals a.v a.vId b.u b.uId)⟩

/-- Java `hashCode()`: `Objects.hashCode(u) + Objects.hashCode(v)`. `javaSame` stands in for the
identity of the `TEdge` object by the bits of its end points: wider than Java's `==` only for two
different edges with the same `NaN` end point, which the triangulation never holds (a `NaN` vertex
gives an empty triangulation, like Java). -/
instance : JavaHashCode TEdge where
  javaHashCode e := JavaHashCode.javaHashCode e.u + JavaHashCode.javaHashCode e.v
  javaSame a b := a.u.sameBits b.u && a.v.sameBits b.v

instance : ToString TEdge := ⟨fun e => s!"{e.u}->{e.v}"⟩

end TEdge

end Elk.Alg.Common
