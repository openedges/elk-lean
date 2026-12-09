import Elk.Core.Math.KVector
/-!
# `KVector` objects as keys of Java hash maps

ELK keys `HashMap`s and `HashSet`s by `KVector` *objects* (`Map<KVector, …>` in SPOrE and
`NaiveMinST`) and compares them with `Objects.equals`. `HashMap.getNode` finds the entry of a key `k`
for a query `q` iff the hash stored with `k` equals `q.hashCode()` and (`k == q` or `q.equals(k)`);
`Objects.equals(a, b)` is `a == b || a.equals(b)`. With `KVector.equals` (`==` on both coordinates)
and `KVector.hashCode` (`Double.hashCode`, the bits of `Double.doubleToLongBits`):

* the **same object** is always found and `Objects.equals` to itself, also with a NaN coordinate;
* a **different object** is `equals` iff both coordinates are `==` (never with a NaN; `-0.0 == 0.0`;
  infinities compare equal), and found as a key iff in addition the hash codes agree, which for
  `equals` values means identical bits: a vector that differs from a key only in the sign of a
  zero is not found (`Double.hashCode(-0.0) != Double.hashCode(0.0)`, the sum `x + reverse(y)` cannot
  make up for it).

The value-based port cannot tell objects apart, so `KVectorObj` adds a stand-in for the object
identity: `id`, where `0` is an object that is identical to no other value, and equal non-zero ids
are the same object. The owner assigns the ids (SPOrE: `1 + ` the index of the vertex whose
`originalVertex` the object is, see `Elk.Alg.Common.Spore.Node.id`). A key is never mutated after it
was put into a map (the callers mutate a vector only before they put it, as Java does), so the hash
stored at insertion is the hash of the current value.
-/
namespace Elk.Core.Math

/-- A `KVector` object: its value `v` and its identity `id` (`0` = shared with no other value). -/
structure KVectorObj where
  /-- The coordinates. -/
  v : KVector
  /-- Object identity (`0`: no other value is the same object). -/
  id : Nat := 0
  deriving Repr, Inhabited

namespace KVectorObj

/-- Java `Objects.equals(a, b)` for two `KVector` objects given by value and identity: the same
object, or `KVector.equals` (`==` on both coordinates). -/
@[inline] def objectsEquals (a : KVector) (aId : Nat) (b : KVector) (bId : Nat) : Bool :=
  (aId != 0 && aId == bId) || (a.x == b.x && a.y == b.y)

/-- Java's `HashMap` key test: equal hash codes and `Objects.equals` (see the module doc). Two
`Objects.equals` vectors can differ only in the signs of zeros, and every such sign changes
`KVector.hashCode()` (`Double.hashCode` is `0` for `0.0` and `0x80000000` for `-0.0`, reversed `0`
and `1` for `y`), so their hash codes agree iff their bits agree (`KVector.sameBits`). -/
@[inline] def keyEquals (a b : KVectorObj) : Bool :=
  KVector.sameBits a.v b.v && objectsEquals a.v a.id b.v b.id

/-- `Std.HashMap`/`Std.HashSet` keys with Java's key test: `==` is `keyEquals`, the hash a function
of the bits (so `==` implies equal hashes). The maps are only searched, never iterated, so the hash
function is not observable. -/
instance : BEq KVectorObj := ⟨keyEquals⟩

instance : Hashable KVectorObj := ⟨fun k => hash k.v⟩

end KVectorObj

end Elk.Core.Math
