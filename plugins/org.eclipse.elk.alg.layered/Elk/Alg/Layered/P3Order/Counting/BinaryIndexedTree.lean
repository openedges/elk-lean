import Elk.Core.Util.Java
/-!
# `org.eclipse.elk.alg.layered.p3order.counting.BinaryIndexedTree`

Fenwick tree over `[0, maxNum)` counting how many entries were added per index (elk-rs
`binary_indexed_tree.rs`). Pure value; the counters keep it behind an `IO.Ref`.

Rust semantics kept: `add` beyond `maxNum` still increments `size` (but no bucket), `rank`
clamps the index to the tree size, `removeAll` ignores out-of-range indices. Both set `outOfRange`
(Java's `numsPerIndex[index]` would throw `ArrayIndexOutOfBoundsException`; a `rank` beyond the tree is
always followed by an `add` of the same index, so the flag also covers it) — the counters that can see
such indices turn it into Java's exception.
-/
namespace Elk.Alg.Layered.P3Order.Counting

/-- `BinaryIndexedTree` (`binarySums` has `maxNum + 1` entries, slot 0 unused). -/
structure BinaryIndexedTree where
  binarySums : Array Int := #[0]
  numsPerIndex : Array Int := #[]
  size : Int := 0
  maxNum : Nat := 0
  /-- An `add`/`removeAll` index was outside `[0, maxNum)` since the tree was created or cleared. -/
  outOfRange : Bool := false
  deriving Inhabited, Repr

namespace BinaryIndexedTree

/-- Lowest set bit of `i` (`i & i.wrapping_neg()`), `i > 0`. -/
@[inline] private def lowbit (i : Nat) : Nat := i - (i &&& (i - 1))

/-- `new BinaryIndexedTree(maxNum)`. -/
def new (maxNum : Nat) : BinaryIndexedTree :=
  { binarySums := Array.replicate (maxNum + 1) 0, numsPerIndex := Array.replicate maxNum 0, size := 0, maxNum }

/-- The update loop of `add`/`removeAll`: `sums[i] += delta` along the parents of `i`
(tail recursive, so the loop state is not boxed). -/
private partial def updateLoop (sums : Array Int) (i : Nat) (delta : Int) : Array Int :=
  if h : i < sums.size then updateLoop (sums.set i (sums[i] + delta)) (i + lowbit i) delta
  else sums

/-- The prefix sum loop of `rank`. -/
private partial def rankLoop (sums : Array Int) (i : Nat) (acc : Int) : Int :=
  if i > 0 then rankLoop sums (i - lowbit i) (acc + sums[i]!) else acc

/-- `add(index)`: one more entry at `index`. -/
def add (t : BinaryIndexedTree) (index : Nat) : BinaryIndexedTree :=
  -- a constructor match keeps the cell and both arrays unshared (updated in place)
  match t with
  | ⟨sums, nums, size, maxNum, outOfRange⟩ =>
    if h : index < nums.size then
      ⟨updateLoop sums (index + 1) 1, nums.set index (nums[index] + 1), size + 1, maxNum, outOfRange⟩
    else ⟨sums, nums, size + 1, maxNum, true⟩

/-- `rank(index)`: number of entries at indices `< index`. -/
def rank (t : BinaryIndexedTree) (index : Nat) : Int :=
  rankLoop t.binarySums (Nat.min index (t.binarySums.size - 1)) 0

/-- `removeAll(index)`: drops all entries at `index`. -/
def removeAll (t : BinaryIndexedTree) (index : Nat) : BinaryIndexedTree :=
  match t with
  | ⟨sums, nums, size, maxNum, outOfRange⟩ =>
    if h : index < nums.size then
      let numEntries := nums[index]
      if numEntries == 0 then ⟨sums, nums, size, maxNum, outOfRange⟩
      else ⟨updateLoop sums (index + 1) (-numEntries), nums.set index 0, size - numEntries, maxNum, outOfRange⟩
    else ⟨sums, nums, size, maxNum, true⟩

/-- `a` with every entry `0`, in place when unshared. -/
private partial def zeroFrom (a : Array Int) (i : Nat) : Array Int :=
  if h : i < a.size then zeroFrom (a.set i 0) (i + 1) else a

/-- `new maxNum` reusing the arrays of `t` when they have the sizes of a tree of `maxNum` buckets
(zeroed in place; Lean only): the same value as `new maxNum`, without allocating. -/
def renew (t : BinaryIndexedTree) (maxNum : Nat) : BinaryIndexedTree :=
  match t with
  | ⟨sums, nums, _, _, _⟩ =>
    if sums.size == maxNum + 1 && nums.size == maxNum then ⟨zeroFrom sums 0, zeroFrom nums 0, 0, maxNum, false⟩
    else new maxNum

/-- elk-rs `reset(maxNum)`: a fresh tree of the new size (Java creates a new tree). -/
def reset (_t : BinaryIndexedTree) (maxNum : Nat) : BinaryIndexedTree := new maxNum

/-- `clear()`: removes all entries, keeps the size. -/
def clear (t : BinaryIndexedTree) : BinaryIndexedTree :=
  { t with binarySums := Array.replicate t.binarySums.size 0, numsPerIndex := Array.replicate t.numsPerIndex.size 0, size := 0,
           outOfRange := false }

/-- `isEmpty()`. -/
def isEmpty (t : BinaryIndexedTree) : Bool := t.size == 0

end BinaryIndexedTree

/-! ## Packed tree loops

The between-layer crossing count (`CrossingsCounter.countCrossingsBetweenLayers` with a snapshot)
keeps a fresh tree of `n` buckets in one array `t` of `2 n + 1` `Nat`s: `t[1..n]` are `binarySums`
(slot `0` unused) and `t[n + 1 + x]` is `numsPerIndex[x]`. Counts never become negative; `size`
is not needed there. Tree indices are `USize`s (`i - lowbit i` is `i &&& (i - 1)`, `lowbit i` is
`i &&& (0 - i)`). -/

namespace BinaryIndexedTree

/-- `t[i] += 1` along the parents of `i` below `bound` (`hb : bound.toNat ≤ t.size`), unchecked. -/
partial def incLoopPackedU (t : Array Nat) (bound : USize) (hb : bound.toNat ≤ t.size) (i : USize) : Array Nat :=
  if h : i < bound then
    have hi : i.toNat < t.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hb
    let t' := t.uset i (t.uget i hi + 1) hi
    incLoopPackedU t' bound (by simp [t', hb]) (i + (i &&& (0 - i)))
  else t

/-- `t[i] -= delta` along the parents of `i` below `bound` (`hb : bound.toNat ≤ t.size`), unchecked. -/
partial def decLoopPackedU (t : Array Nat) (bound : USize) (hb : bound.toNat ≤ t.size) (i : USize) (delta : Nat) :
    Array Nat :=
  if h : i < bound then
    have hi : i.toNat < t.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hb
    let t' := t.uset i (t.uget i hi - delta) hi
    decLoopPackedU t' bound (by simp [t', hb]) (i + (i &&& (0 - i))) delta
  else t

/-- The prefix sum loop of `rank` on the packed sums (`hi : i.toNat < t.size`), unchecked. -/
partial def rankLoopPackedU (t : Array Nat) (i : USize) (hi : i.toNat < t.size) (acc : Nat) : Nat :=
  if i == 0 then acc
  else
    let next := i &&& (i - 1)
    have hnext : next.toNat < t.size := by
      have hle : next.toNat ≤ i.toNat := by
        simpa [next, USize.toNat_and] using Nat.and_le_left (n := i.toNat) (m := (i - 1).toNat)
      exact Nat.lt_of_le_of_lt hle hi
    rankLoopPackedU t next hnext (acc + t.uget i hi)

/-- Fallback `incLoopPacked` when `bound.toNat > t.size`. -/
private partial def incLoopPackedSlow (t : Array Nat) (bound i : USize) : Array Nat :=
  if i < bound then
    if h : i.toNat < t.size then incLoopPackedSlow (t.uset i (t.uget i h + 1) h) bound (i + (i &&& (0 - i)))
    else t
  else t

/-- Fallback `decLoopPacked` when `bound.toNat > t.size`. -/
private partial def decLoopPackedSlow (t : Array Nat) (bound i : USize) (delta : Nat) : Array Nat :=
  if i < bound then
    if h : i.toNat < t.size then decLoopPackedSlow (t.uset i (t.uget i h - delta) h) bound (i + (i &&& (0 - i))) delta
    else t
  else t

/-- `t[i] += 1` along the parents of `i` below `bound` (`n + 1`; `add`'s update loop). -/
@[inline] def incLoopPacked (t : Array Nat) (bound i : USize) : Array Nat :=
  if hb : bound.toNat ≤ t.size then incLoopPackedU t bound hb i
  else incLoopPackedSlow t bound i

/-- `t[i] -= delta` along the parents of `i` below `bound` (`removeAll`'s update loop). -/
@[inline] def decLoopPacked (t : Array Nat) (bound i : USize) (delta : Nat) : Array Nat :=
  if hb : bound.toNat ≤ t.size then decLoopPackedU t bound hb i delta
  else decLoopPackedSlow t bound i delta

/-- The prefix sum loop of `rank` on the packed sums. -/
@[inline] def rankLoopPacked (t : Array Nat) (i : USize) (acc : Nat) : Nat :=
  if hi : i.toNat < t.size then rankLoopPackedU t i hi acc
  else acc

/-- `rank(index)` of a packed tree of `n` buckets. -/
@[inline] def rankPacked (t : Array Nat) (n index : Nat) : Nat :=
  rankLoopPacked t (Nat.min index n).toUSize 0

/-! ### Unboxed `FloatArray` packed tree loops

An IEEE-754 `Float` (`double`) represents every integer in `[0, 2^53]` exactly, and `FloatArray` is
an unboxed contiguous `double[]` on both 64-bit native and 32-bit WASM (`uget`/`uset` without scalar
tagging, overflow checks, or `lean_dec` on overwrites). Callers guard on the total number of entries
staying well below `2^53` and fall back to the `Nat` packed tree otherwise. -/

/-- `0.0` as a module constant (avoids per-call literal parsing in hot loops). -/
private def bitFloatZero : Float := 0.0

/-- `1.0` as a module constant (avoids per-call literal parsing in hot loops). -/
private def bitFloatOne : Float := 1.0

/-- `FloatArray.uset` preserves `size`. -/
theorem floatArray_size_uset (a : FloatArray) (i : USize) (v : Float) (h : i.toNat < a.size) :
    (a.uset i v h).size = a.size := by
  cases a; exact Array.size_set _

/-- Appends `n` zeros to `a`. -/
partial def fillFloatZero (n i : Nat) (a : FloatArray) : FloatArray :=
  if i < n then fillFloatZero n (i + 1) (a.push bitFloatZero) else a

/-- Zeros `a[i .. bound)` in place, unchecked. -/
partial def zeroFloatRangeU (a : FloatArray) (bound : USize) (hb : bound.toNat ≤ a.size) (i : USize) : FloatArray :=
  if h : i < bound then
    have hi : i.toNat < a.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hb
    let a' := a.uset i bitFloatZero hi
    have hb' : bound.toNat ≤ a'.size := by rw [floatArray_size_uset]; exact hb
    zeroFloatRangeU a' bound hb' (i + 1)
  else a

/-- Ensures `a` has size at least `need` and zeros `a[0 .. need)` in place when unshared. -/
def prepareFloatTree (a : FloatArray) (need : Nat) : FloatArray :=
  let a := if a.size < need then fillFloatZero (need - a.size) 0 a else a
  let b := need.toUSize
  if hb : b.toNat ≤ a.size then zeroFloatRangeU a b hb 0
  else fillFloatZero need 0 (FloatArray.emptyWithCapacity need)

/-- `t[i] += 1.0` along the parents of `i` below `bound` (`hb : bound.toNat ≤ t.size`), unchecked. -/
partial def incLoopFloatU (t : FloatArray) (bound : USize) (hb : bound.toNat ≤ t.size) (i : USize) : FloatArray :=
  if h : i < bound then
    have hi : i.toNat < t.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hb
    let t' := t.uset i (t.uget i hi + bitFloatOne) hi
    have hb' : bound.toNat ≤ t'.size := by rw [floatArray_size_uset]; exact hb
    incLoopFloatU t' bound hb' (i + (i &&& (0 - i)))
  else t

/-- `t[i] -= delta` along the parents of `i` below `bound` (`hb : bound.toNat ≤ t.size`), unchecked. -/
partial def decLoopFloatU (t : FloatArray) (bound : USize) (hb : bound.toNat ≤ t.size) (i : USize) (delta : Float) :
    FloatArray :=
  if h : i < bound then
    have hi : i.toNat < t.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hb
    let t' := t.uset i (t.uget i hi - delta) hi
    have hb' : bound.toNat ≤ t'.size := by rw [floatArray_size_uset]; exact hb
    decLoopFloatU t' bound hb' (i + (i &&& (0 - i))) delta
  else t

/-- The prefix sum loop of `rank` on a `FloatArray` packed tree (`hi : i.toNat < t.size`), unchecked. -/
partial def rankLoopFloatU (t : FloatArray) (i : USize) (hi : i.toNat < t.size) (acc : Float) : Float :=
  if i == 0 then acc
  else
    let next := i &&& (i - 1)
    have hnext : next.toNat < t.size := by
      have hle : next.toNat ≤ i.toNat := by
        simpa [next, USize.toNat_and] using Nat.and_le_left (n := i.toNat) (m := (i - 1).toNat)
      exact Nat.lt_of_le_of_lt hle hi
    rankLoopFloatU t next hnext (acc + t.uget i hi)

/-- `rank(index)` of a `FloatArray` packed tree of `n` buckets. -/
@[inline] def rankFloatPacked (t : FloatArray) (n index : Nat) : Nat :=
  let idx := (Nat.min index n).toUSize
  if hi : idx.toNat < t.size then (rankLoopFloatU t idx hi bitFloatZero).toUInt64.toNat else 0

/-- `t[i] += 1.0` along the parents of `i` below `bound` (`FloatArray` packed tree). -/
@[inline] def incFloatPacked (t : FloatArray) (bound i : USize) : FloatArray :=
  if hb : bound.toNat ≤ t.size then incLoopFloatU t bound hb i else t

end BinaryIndexedTree

/-- Rust `x as usize` for an `i32` position/id: negative values wrap to huge indices (which
every consumer treats as out of range). -/
@[inline] def asUsize (v : Int) : Nat :=
  match v with
  | .ofNat n => n
  -- `-(m + 1) + 2^64`, `0` below `-2^64` (no `Int` comparison or big literal on the fast path)
  | .negSucc m => if (m + 1) >>> 64 != 0 then 0 else ((0 : UInt64) - (m + 1).toUInt64).toNat

end Elk.Alg.Layered.P3Order.Counting
