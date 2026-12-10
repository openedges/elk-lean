import Elk.Alg.Common.Geometry.TEdge
import Elk.Alg.Common.Spore.InternalProperties
/-!
# `org.eclipse.elk.alg.common.TTriangle`

Representation of a triangle (`TTriangle.java`, elk-rs `t_triangle.rs`).

Equality follows Java `equals`: two triangles are equal if every vertex of the other is a vertex of
this one (order independent), each vertex compared with `Objects.equals` (the same object, or
`KVector ==`; the identities `aId`, `bId`, `cId` are `KVectorObj.id`s). The Java `hashCode()` is the
sum of the vertex hashes (order independent; elk-rs hashed `a`, `b`, `c` in order, so its sets only
identified triangles with the same vertex order).
-/
namespace Elk.Alg.Common

open Elk.Core.Util Elk.Core.Math Elk.Alg.Common.Spore

/-- Rust `calculate_circumcenter(a, b, c)`. -/
def TTriangle.calculateCircumcenter (a b c : KVector) : KVector :=
  let ab := b - a
  let ac := c - a
  let bc := c - b
  let e := ab.x * (a.x + b.x) + ab.y * (a.y + b.y)
  let f := ac.x * (a.x + c.x) + ac.y * (a.y + c.y)
  let g := 2.0 * (ab.x * bc.y - ab.y * bc.x)
  let px := (ac.y * e - ab.y * f) / g
  let py := (ab.x * f - ac.x * e) / g
  ⟨px, py⟩

/-- `org.eclipse.elk.alg.common.TTriangle` (Rust `TTriangle`). Build it with `TTriangle.new`
so that the derived fields are consistent. -/
structure TTriangle where
  /-- Vertex a. -/
  a : KVector
  /-- Vertex b. -/
  b : KVector
  /-- Vertex c. -/
  c : KVector
  /-- Identity of the `a` object (`KVectorObj.id`; `0`: shared with no other vertex). -/
  aId : Nat := 0
  /-- Identity of the `b` object. -/
  bId : Nat := 0
  /-- Identity of the `c` object. -/
  cId : Nat := 0
  /-- The three edges `(a,b)`, `(b,c)`, `(c,a)`. -/
  tEdges : Array TEdge
  /-- The vertices `a`, `b`, `c`. -/
  vertices : Array KVector
  /-- The circumcenter (computed once in the constructor). -/
  circumcenter : KVector
  deriving Repr, Inhabited

namespace TTriangle

/-- `new TTriangle(a, b, c)` of three `KVector` objects with their identities. -/
def newObj (a b c : KVectorObj) : TTriangle :=
  { a := a.v, b := b.v, c := c.v, aId := a.id, bId := b.id, cId := c.id
    tEdges := #[TEdge.newObj a b, TEdge.newObj b c, TEdge.newObj c a]
    vertices := #[a.v, b.v, c.v]
    circumcenter := calculateCircumcenter a.v b.v c.v }

/-- `TTriangle::new(a, b, c)` of three objects that are identical to no other vertex. -/
def new (a b c : KVector) : TTriangle := newObj ⟨a, 0⟩ ⟨b, 0⟩ ⟨c, 0⟩

/-- `getCircumcenter()`. -/
@[inline] def getCircumcenter (t : TTriangle) : KVector := t.circumcenter

/-- `inCircumcircle(v)`: `v` lies strictly inside the circumcircle (fuzzy, with
`InternalProperties.FUZZINESS`). -/
def inCircumcircle (t : TTriangle) (v : KVector) : Bool :=
  InternalProperties.fuzzyCompare (t.circumcenter.distance v) (t.circumcenter.distance t.a)
    InternalProperties.FUZZINESS < 0

/-- `containsEdge(edge)` (unordered `TEdge` equality). -/
def containsEdge (t : TTriangle) (edge : TEdge) : Bool := t.tEdges.any (· == edge)

/-- `contains(vertex)` of the object `vertex` with identity `id`: `Objects.equals` with `a`, `b` or
`c` (the same object, or `KVector ==`). -/
@[inline] def containsVertexObj (t : TTriangle) (vertex : KVector) (id : Nat) : Bool :=
  KVectorObj.objectsEquals vertex id t.a t.aId || KVectorObj.objectsEquals vertex id t.b t.bId
    || KVectorObj.objectsEquals vertex id t.c t.cId

/-- `containsVertex(vertex)` of an object that is none of the vertices (`KVector ==`). -/
def containsVertex (t : TTriangle) (vertex : KVector) : Bool := t.containsVertexObj vertex 0

/-- Java `equals`: the other triangle's vertices are all vertices of this one. -/
instance : BEq TTriangle :=
  ⟨fun s o => s.containsVertexObj o.a o.aId && s.containsVertexObj o.b o.bId
    && s.containsVertexObj o.c o.cId⟩

/-- Java `hashCode()`: `Objects.hashCode(a) + Objects.hashCode(b) + Objects.hashCode(c)`. `javaSame`
stands in for the identity of the `TTriangle` object by the bits of its vertices (see `TEdge`: wider
than Java's `==` only with `NaN` vertices, which the triangulation never holds). -/
instance : JavaHashCode TTriangle where
  javaHashCode t := JavaHashCode.javaHashCode t.a + JavaHashCode.javaHashCode t.b + JavaHashCode.javaHashCode t.c
  javaSame s o := s.a.sameBits o.a && s.b.sameBits o.b && s.c.sameBits o.c

end TTriangle

end Elk.Alg.Common
