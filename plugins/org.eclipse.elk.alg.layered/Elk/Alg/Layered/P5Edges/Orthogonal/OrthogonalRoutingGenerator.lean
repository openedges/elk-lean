import Std.Data.HashMap
import Elk.Alg.Layered.P5Edges.Orthogonal.HyperEdgeCycleDetector
import Elk.Alg.Layered.P5Edges.Orthogonal.HyperEdgeSegmentSplitter
import Elk.Alg.Layered.P5Edges.Orthogonal.Direction
import Elk.Core.Util.ElkTrace
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.p5edges.orthogonal.OrthogonalRoutingGenerator`

Port of elk-rs `p5edges/orthogonal/orthogonal_routing_generator.rs`: orthogonal routing of the edges
between two layers (or, for the hierarchical port router, between nodes and external port dummies).

`routeEdges`:
1. creates one hyperedge segment per set of connected output ports on the source side of the source
   layer, then of the target layer (`createHyperEdgeSegments`, depth-first over connected ports);
2. sets the critical conflict threshold to `0.2 ×` the minimum distance of distinct incoming
   (outgoing) connection coordinates and creates the pairwise dependencies (critical for coordinates
   closer than that threshold, else weighted by conflicts and crossings);
3. with at least two critical dependencies, breaks critical cycles by splitting segments
   (`HyperEdgeSegmentSplitter`), then reverses (weight > 0) or removes (weight 0) the dependencies
   closing non-critical cycles (`HyperEdgeCycleDetector`, with the graph's `RANDOM`);
4. assigns routing slots by topological numbering (segments with only outgoing connections and no
   outgoing dependencies are pulled to the right) and lets the routing strategy add bend and junction
   points; returns the number of slots used.

The segments live in a local `SegmentGraph` (see `HyperEdgeSegment`). Rust's `port_to_segment_map`
(`FxHashMap` keyed by port pointer) is only used for membership and lookup, so its iteration order is
irrelevant; it is a `Std.HashMap LPortId Nat`.

Random numbers: Rust clones the graph's `RANDOM` (an `Arc`-shared state, so the draws advance the
graph's generator) or uses a fresh `Random::default()` (seed 0, not stored) when it is missing; the
port does the same and writes the advanced generator back only in the first case.

Performance notes: the loops over segment pairs and dependencies are tail-recursive pure functions
that read the arena and thread only what they change (`SegmentGraph` updates are in place, see
`HyperEdgeSegmentDependency`); `topologicalNumbering` keeps slots and weights in local arrays;
`minimumDifference` sorts a `FloatArray` by the `total_cmp` key.
-/

namespace Elk.Alg.Layered.P5Edges.Orthogonal

open Elk.Graph Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Alg.Layered.Graph Elk.Alg.Layered.Options
  Elk.Alg.Layered.P5Edges Elk.Alg.Layered.P5Edges.Orthogonal.Direction LayeredM

/-- `OrthogonalRoutingGenerator`. `criticalConflictThreshold` is recomputed by every `routeEdges` call. -/
structure OrthogonalRoutingGenerator where
  /-- `routing_direction`. -/
  routingDirection : RoutingDirection
  /-- `routing_strategy`. -/
  routingStrategy : BaseRoutingDirectionStrategy
  /-- `edge_spacing`. -/
  edgeSpacing : Float
  /-- `conflict_threshold` (`CONFLICT_THRESHOLD_FACTOR * edgeSpacing`). -/
  conflictThreshold : Float
  /-- `critical_conflict_threshold`. -/
  criticalConflictThreshold : Float := fl0p0
  /-- `debug_prefix` (only used by the `ELK_TRACE_ORTHO` output). -/
  debugPrefix : Option String := none

namespace OrthogonalRoutingGenerator

/-- `CRITICAL_CONFLICTS_DETECTED`. -/
def CRITICAL_CONFLICTS_DETECTED : Int := -1
/-- `CONFLICT_THRESHOLD_FACTOR`. -/
def CONFLICT_THRESHOLD_FACTOR : Float := 0.5
/-- `CRITICAL_CONFLICT_THRESHOLD_FACTOR`. -/
def CRITICAL_CONFLICT_THRESHOLD_FACTOR : Float := 0.2
/-- `CONFLICT_PENALTY`. -/
def CONFLICT_PENALTY : Int := 1
/-- `CROSSING_PENALTY`. -/
def CROSSING_PENALTY : Int := 16

/-- `new OrthogonalRoutingGenerator(direction, edgeSpacing, debugPrefix)`. -/
def new (direction : RoutingDirection) (edgeSpacing : Float) (debugPrefix : Option String := none) :
    OrthogonalRoutingGenerator :=
  { routingDirection := direction
    routingStrategy := BaseRoutingDirectionStrategy.forRoutingDirection direction
    edgeSpacing := edgeSpacing
    conflictThreshold := CONFLICT_THRESHOLD_FACTOR * edgeSpacing
    criticalConflictThreshold := 0.0
    debugPrefix := debugPrefix }

/-- Loop of `countCrossings` from index `k` (tail recursive, unboxed `FloatArray`). -/
private partial def countCrossingsFrom (posis : FloatArray) (start stop : Float) (k : Nat) (crossings : Int) : Int :=
  if h : k < posis.size then
    let pos := posis[k]
    if pos > stop then crossings
    else countCrossingsFrom posis start stop (k + 1) (if pos >= start then crossings + 1 else crossings)
  else crossings

/-- `countCrossings(posis, start, end)`: how many of the sorted `posis` lie in `[start, end]`. -/
def countCrossings (posis : FloatArray) (start stop : Float) : Int :=
  countCrossingsFrom posis start stop 0 0

/-- Merge loop of `countConflicts` at indices `i`, `j` (values `pos1`, `pos2`); tail recursive with
unboxed `Float` parameters (a `while` loop would box its six-variable state on every step). -/
private partial def countConflictsFrom (posis1 posis2 : FloatArray) (critical threshold : Float)
    (i j : Nat) (pos1 pos2 : Float) (conflicts : Int) : Int :=
  if pos1 > pos2 - critical && pos1 < pos2 + critical then CRITICAL_CONFLICTS_DETECTED
  else
    let conflicts := if pos1 > pos2 - threshold && pos1 < pos2 + threshold then conflicts + 1 else conflicts
    if pos1 <= pos2 && i + 1 < posis1.size then
      countConflictsFrom posis1 posis2 critical threshold (i + 1) j (posis1.get! (i + 1)) pos2 conflicts
    else if pos2 <= pos1 && j + 1 < posis2.size then
      countConflictsFrom posis1 posis2 critical threshold i (j + 1) pos1 (posis2.get! (j + 1)) conflicts
    else conflicts

/-- `countConflicts(posis1, posis2)`: merges the two sorted coordinate lists and counts pairs closer than
the conflict threshold; `CRITICAL_CONFLICTS_DETECTED` as soon as a pair is closer than the critical
threshold. Like Java/Rust, when one list is exhausted on equal values the other may still advance. -/
def countConflicts (gen : OrthogonalRoutingGenerator) (posis1 posis2 : FloatArray) : Int :=
  if posis1.isEmpty || posis2.isEmpty then 0
  else countConflictsFrom posis1 posis2 gen.criticalConflictThreshold gen.conflictThreshold 0 0
    (posis1.get! 0) (posis2.get! 0) 0

/-- `countCrossings` loop with an unboxed count and unchecked `FloatArray.uget`. -/
private partial def crossingCountU (posis : FloatArray) (start stop : Float) (k : USize) (crossings : UInt64) : UInt64 :=
  if h : k < posis.usize then
    let pos := posis.uget k (by
      have h1 : k.toNat < posis.usize.toNat := USize.lt_iff_toNat_lt.mp h
      have h2 : posis.usize.toNat ≤ posis.size := by simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
      omega)
    if pos > stop then crossings
    else crossingCountU posis start stop (k + 1) (if pos >= start then crossings + 1 else crossings)
  else crossings

/-- `CRITICAL_CONFLICTS_DETECTED` of `conflictCount`. -/
private def CRITICAL_CONFLICTS : UInt64 := 0xFFFFFFFFFFFFFFFF

/-- `countConflictsFrom` with an unboxed count (`CRITICAL_CONFLICTS` for a critical conflict) and
unchecked `FloatArray.uget`. -/
private partial def conflictCountFromU (posis1 posis2 : FloatArray) (critical threshold : Float)
    (i j : USize) (pos1 pos2 : Float) (conflicts : UInt64) : UInt64 :=
  if pos1 > pos2 - critical && pos1 < pos2 + critical then CRITICAL_CONFLICTS
  else
    let conflicts := if pos1 > pos2 - threshold && pos1 < pos2 + threshold then conflicts + 1 else conflicts
    if h1 : pos1 <= pos2 ∧ i + 1 < posis1.usize then
      let ni := i + 1
      let p1 := posis1.uget ni (by
        have ha : ni.toNat < posis1.usize.toNat := USize.lt_iff_toNat_lt.mp h1.2
        have hb : posis1.usize.toNat ≤ posis1.size := by simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
        omega)
      conflictCountFromU posis1 posis2 critical threshold ni j p1 pos2 conflicts
    else if h2 : pos2 <= pos1 ∧ j + 1 < posis2.usize then
      let nj := j + 1
      let p2 := posis2.uget nj (by
        have ha : nj.toNat < posis2.usize.toNat := USize.lt_iff_toNat_lt.mp h2.2
        have hb : posis2.usize.toNat ≤ posis2.size := by simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
        omega)
      conflictCountFromU posis1 posis2 critical threshold i nj pos1 p2 conflicts
    else conflicts

/-- `countConflicts` with an unboxed count (`CRITICAL_CONFLICTS` for a critical conflict). -/
@[inline] private def conflictCount (critical threshold : Float) (posis1 posis2 : FloatArray) : UInt64 :=
  if h : 0 < posis1.size ∧ 0 < posis2.size then
    conflictCountFromU posis1 posis2 critical threshold 0 0 posis1[0] posis2[0] 0
  else 0

/-- `CONFLICT_PENALTY` as `UInt64`. -/
private def CONFLICT_PENALTY_U64 : UInt64 := CONFLICT_PENALTY.toNat.toUInt64
/-- `CROSSING_PENALTY` as `UInt64`. -/
private def CROSSING_PENALTY_U64 : UInt64 := CROSSING_PENALTY.toNat.toUInt64

/-- The regular dependency (or zero-weight pair) of two non-degenerate segments without critical
conflicts, from the orderings' penalties `CONFLICT_PENALTY * conflicts + CROSSING_PENALTY * crossings`
(non-negative, so computed in `UInt64`). -/
private def addRegularDependency (g : SegmentGraph) (i1 i2 : Nat) (depValue1 depValue2 : UInt64) : SegmentGraph :=
  if depValue1 < depValue2 then g.addDependencyU64 false i1 i2 (depValue2 - depValue1)
  else if depValue1 > depValue2 then g.addDependencyU64 false i2 i1 (depValue1 - depValue2)
  else if depValue1 > 0 && depValue2 > 0 then
    (g.addDependencyU64 false i1 i2 0).addDependencyU64 false i2 i1 0
  else g

/-- Whether a segment ending at `endLeft` lies so far left of a segment starting at `startRight` that
no pair of their connection coordinates `p ≤ endLeft < startRight ≤ q` passes the conflict tests of
`countConflicts` for either threshold `t`: `p > q - t` and `q < p + t` are false for all such pairs
once they are false for `p = endLeft`, `q = startRight` (rounded subtraction and addition are
monotone; a `NaN` result makes a test false). The crossing counts of the two segments are `0` as
well, so `createDependencyIfNecessary` adds nothing. Only valid when both segments'
`extentBoundsCoordinates` hold. -/
@[inline] private def separated (endLeft startRight critical threshold : Float) : Bool :=
  endLeft < startRight &&
    !(endLeft > startRight - critical) && !(startRight < endLeft + critical) &&
    !(endLeft > startRight - threshold) && !(startRight < endLeft + threshold)

/-- Core of `createDependency` when `he1` has already been unpacked and verified non-degenerate. -/
@[inline] private def createDependencyWith1 (critical threshold : Float) (i1 : Nat)
    (start1 end1 : Float) (in1 out1 : FloatArray) (bounded1 : Bool) (g : SegmentGraph) (i2 : Nat) : SegmentGraph :=
  let he2 := g.segment i2
  let start2 := he2.startPosition
  let end2 := he2.endPosition
  if (start2 - end2).abs < TOLERANCE then g
  else if bounded1 && he2.extentBoundsCoordinates &&
      (separated end1 start2 critical threshold || separated end2 start1 critical threshold) then g
  else
    let in2 := he2.incomingConnectionCoordinates
    let out2 := he2.outgoingConnectionCoordinates
    let conflicts1 := conflictCount critical threshold out1 in2
    let conflicts2 := conflictCount critical threshold out2 in1
    let critical1 := conflicts1 == CRITICAL_CONFLICTS
    let critical2 := conflicts2 == CRITICAL_CONFLICTS
    if critical1 || critical2 then
      let g := if critical1 then g.addDependency true i2 i1 CRITICAL_DEPENDENCY_WEIGHT else g
      if critical2 then g.addDependency true i1 i2 CRITICAL_DEPENDENCY_WEIGHT else g
    else
      let crossings1 := crossingCountU out1 start2 end2 0 0 + crossingCountU in2 start1 end1 0 0
      let crossings2 := crossingCountU out2 start1 end1 0 0 + crossingCountU in1 start2 end2 0 0
      addRegularDependency g i1 i2 (CONFLICT_PENALTY_U64 * conflicts1 + CROSSING_PENALTY_U64 * crossings1)
        (CONFLICT_PENALTY_U64 * conflicts2 + CROSSING_PENALTY_U64 * crossings2)

/-- `createDependencyIfNecessary(he1, he2)` on segments `i1`, `i2`, without the critical dependency
count: critical dependencies for critical conflicts, otherwise a regular dependency weighted by the
difference of the two orderings' conflict and crossing penalties (two zero-weight dependencies on a
tie with positive values). Degenerate segments (extent below `TOLERANCE`) get none, nor do segments
`separated` from each other (whose conflicts and crossings are all `0`, so the counting is skipped).
The segments are only read before the first dependency is added; the counts are unboxed `UInt64`
values. -/
def createDependency (gen : OrthogonalRoutingGenerator) (g : SegmentGraph) (i1 i2 : Nat) : SegmentGraph :=
  let he1 := g.segment i1
  let start1 := he1.startPosition
  let end1 := he1.endPosition
  if (start1 - end1).abs < TOLERANCE then g
  else
    createDependencyWith1 gen.criticalConflictThreshold gen.conflictThreshold i1 start1 end1
      he1.incomingConnectionCoordinates he1.outgoingConnectionCoordinates he1.extentBoundsCoordinates g i2

/-- Number of critical dependencies among the dependencies `d, d + 1, …` of `g`, plus `count`. -/
private partial def countCriticalFrom (g : SegmentGraph) (d : Nat) (count : Int) : Int :=
  if d < g.dependencyCount then countCriticalFrom g (d + 1) (if g.depIsCritical d then count + 1 else count)
  else count

/-- `createDependencyIfNecessary(he1, he2)` on segments `i1`, `i2` (see `createDependency`), also
returning the number of critical dependencies created. -/
def createDependencyIfNecessary (gen : OrthogonalRoutingGenerator) (g : SegmentGraph) (i1 i2 : Nat) : SegmentGraph × Int :=
  let before := g.dependencyCount
  let g := gen.createDependency g i1 i2
  (g, countCriticalFrom g before 0)

/-- Inner row loop of `createDependenciesFrom` for fixed non-degenerate segment `i1` over `j ∈ [j0, n)`. -/
private partial def createDependenciesRow (critical threshold : Float) (i1 : Nat)
    (start1 end1 : Float) (in1 out1 : FloatArray) (bounded1 : Bool) (n j : Nat) (g : SegmentGraph) : SegmentGraph :=
  if j < n then
    createDependenciesRow critical threshold i1 start1 end1 in1 out1 bounded1 n (j + 1)
      (createDependencyWith1 critical threshold i1 start1 end1 in1 out1 bounded1 g j)
  else g

/-- The pairwise loop of `routeEdges` from row `i` on: `createDependencyIfNecessary` for every
pair of segments `i < j < n`, row by row; unpacks `he1` once per row and skips degenerate rows. -/
private partial def createDependenciesRows (critical threshold : Float) (n i : Nat) (g : SegmentGraph) : SegmentGraph :=
  if i + 1 < n then
    let he1 := g.segment i
    let start1 := he1.startPosition
    let end1 := he1.endPosition
    let g := if (start1 - end1).abs < TOLERANCE then g
      else createDependenciesRow critical threshold i start1 end1 he1.incomingConnectionCoordinates
        he1.outgoingConnectionCoordinates he1.extentBoundsCoordinates n (i + 1) g
    createDependenciesRows critical threshold n (i + 1) g
  else g

/-! ### Fast pairwise dependency creation on flat SoA arrays + inline `(1, 1)` specialization

In non-hyperedge layers (including all of `layered_xlarge`/`layered_large`/`routing_orthogonal`),
every active segment has exactly one incoming and one outgoing non-NaN coordinate (`(1, 1)`).
Pre-extracting non-degenerate segments into flat `FloatArray`s (`starts`, `ends`, `in0`, `out0`)
and `origCodes` (1-based segment codes) lets the O(N²) loop:
1. skip degenerate segments once in O(N);
2. keep the per-segment working set in L1 cache (zero `HyperEdgeSegment` / `FloatArray` derefs);
3. inline `conflictCount`, `crossingCountU`, and `separated` with hoisted `i1` terms (`in1 ± critical`,
   `in1 ± threshold`, `end1 + tMax`, `start1 - tMax`), where `tMax = max(critical, threshold)` is
   exact for finite non-negative thresholds by IEEE-754 monotonicity;
4. push packed `endsWord` / `weightWord` directly into flat `endsHead` / `weightsHead` arrays while
   within `COLUMN_HEAD`, avoiding per-dependency `SegmentGraph` / `DependencyTable` calls and
   tracking `criticalCount` on the fly. -/

private structure ActiveSegments where
  origCodes : Array Nat
  starts : FloatArray
  ends : FloatArray
  in0 : FloatArray
  out0 : FloatArray
  flags : ByteArray
  allSimple11 : Bool
  deriving Inhabited

private partial def extractActiveLoop (segments : Array HyperEdgeSegment) (i : Nat)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (flags : ByteArray)
    (allSimple11 : Bool) : ActiveSegments :=
  if h : i < segments.size then
    let seg := segments[i]
    let s := seg.startPosition
    let e := seg.endPosition
    if (s - e).abs < TOLERANCE then
      extractActiveLoop segments (i + 1) origCodes starts ends in0 out0 flags allSimple11
    else
      let inArr := seg.incomingConnectionCoordinates
      let outArr := seg.outgoingConnectionCoordinates
      let inVal := if hi : 0 < inArr.size then inArr[0] else fl0p0
      let outVal := if ho : 0 < outArr.size then outArr[0] else fl0p0
      let is11 := seg.extentBoundsCoordinates && inArr.size == 1 && outArr.size == 1
      let fl : UInt8 := if is11 then 3 else if seg.extentBoundsCoordinates then 1 else 0
      extractActiveLoop segments (i + 1) (origCodes.push (i + 1)) (starts.push s) (ends.push e)
        (in0.push inVal) (out0.push outVal) (flags.push fl) (allSimple11 && is11)
  else ⟨origCodes, starts, ends, in0, out0, flags, allSimple11⟩

private structure FlatDepsAcc where
  endsHead : Array Nat
  weightsHead : Array Nat
  critCount : UInt64
  deriving Inhabited

/-- Inner `j` loop for an all-`(1, 1)` bounded layer pushing directly into `endsHead`/`weightsHead`.
Reads only `in0`/`out0` (deriving `start2`/`end2` in registers via `min`/`max`, halving memory loads)
with a single deduplicated body and `UInt64` `critCount`. -/
private partial def createDepsRowSimple11 (critical threshold tMax : Float)
    (s1Code s1CodeShift : UInt64)
    (start1 end1 in1Val out1Val end1PlusT start1MinusT : Float)
    (in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh : Float)
    (origCodes : Array Nat) (in0 out0 : FloatArray) (m j : USize)
    (hCodes : m.toNat ≤ origCodes.size) (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size)
    (endsHead weightsHead : Array Nat) (critCount : UInt64) : FlatDepsAcc :=
  if h : j < m then
    have hjI : j.toNat < in0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    have hjO : j.toNat < out0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let in2Val := in0.uget j hjI
    let out2Val := out0.uget j hjO
    let start2 := if in2Val <= out2Val then in2Val else out2Val
    let end2 := if in2Val <= out2Val then out2Val else in2Val
    let sep :=
      if end1 < start2 then !(end1 > start2 - tMax) && !(start2 < end1PlusT)
      else end2 < start1 && !(end2 > start1MinusT) && !(start1 < end2 + tMax)
    if sep then
      createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
        end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
        origCodes in0 out0 m (j + 1) hCodes hI hO endsHead weightsHead critCount
    else
      let crit1 := out1Val > in2Val - critical && out1Val < in2Val + critical
      let crit2 := out2Val > in1MinusCrit && out2Val < in1PlusCrit
      if crit1 || crit2 then
        have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
        let s2Code := (origCodes.uget j hjC).toUInt64
        let (endsHead, weightsHead, critCount) :=
          if crit1 then (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        let (endsHead, weightsHead, critCount) :=
          if crit2 then (endsHead.push (s1CodeShift ||| s2Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
          origCodes in0 out0 m (j + 1) hCodes hI hO endsHead weightsHead critCount
      else
        let conf1 : UInt64 := if out1Val > in2Val - threshold && out1Val < in2Val + threshold then 1 else 0
        let conf2 : UInt64 := if out2Val > in1MinusThresh && out2Val < in1PlusThresh then 1 else 0
        let c1 : UInt64 := (if out1Val <= end2 && out1Val >= start2 then 1 else 0) +
          (if in2Val <= end1 && in2Val >= start1 then 1 else 0)
        let c2 : UInt64 := (if out2Val <= end1 && out2Val >= start1 then 1 else 0) +
          (if in1Val <= end2 && in1Val >= start2 then 1 else 0)
        let dv1 := conf1 + (c1 <<< 4)
        let dv2 := conf2 + (c2 <<< 4)
        if dv1 < dv2 then
          have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
          let s2Code := (origCodes.uget j hjC).toUInt64
          createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
            end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
            origCodes in0 out0 m (j + 1) hCodes hI hO
            (endsHead.push (s1CodeShift ||| s2Code).toNat) (weightsHead.push ((dv2 - dv1) <<< 2).toNat) critCount
        else if dv1 > dv2 then
          have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
          let s2Code := (origCodes.uget j hjC).toUInt64
          createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
            end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
            origCodes in0 out0 m (j + 1) hCodes hI hO
            (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat) (weightsHead.push ((dv1 - dv2) <<< 2).toNat) critCount
        else if dv1 > 0 then
          have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
          let s2Code := (origCodes.uget j hjC).toUInt64
          createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
            end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
            origCodes in0 out0 m (j + 1) hCodes hI hO
            ((endsHead.push (s1CodeShift ||| s2Code).toNat).push ((s2Code <<< 31) ||| s1Code).toNat)
            ((weightsHead.push 0).push 0) critCount
        else
          createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
            end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
            origCodes in0 out0 m (j + 1) hCodes hI hO endsHead weightsHead critCount
  else ⟨endsHead, weightsHead, critCount⟩

/-- Chunked fallback row for all-`(1, 1)` segments once `endsHead.size` approaches `COLUMN_HEAD`. -/
private partial def createDepsRowSimple11Chunked (critical threshold tMax : Float)
    (i1 : Nat) (start1 end1 in1Val out1Val end1PlusT start1MinusT : Float)
    (in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh : Float)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (m j : USize)
    (hCodes : m.toNat ≤ origCodes.size) (hS : m.toNat ≤ starts.size) (hE : m.toNat ≤ ends.size)
    (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size)
    (g : SegmentGraph) (critCount : Nat) : SegmentGraph × Nat :=
  if h : j < m then
    have hjS : j.toNat < starts.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    have hjE : j.toNat < ends.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let start2 := starts.uget j hjS
    let end2 := ends.uget j hjE
    let sep :=
      if end1 < start2 then !(end1 > start2 - tMax) && !(start2 < end1PlusT)
      else end2 < start1 && !(end2 > start1MinusT) && !(start1 < end2 + tMax)
    if sep then
      createDepsRowSimple11Chunked critical threshold tMax i1 start1 end1 in1Val out1Val
        end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
        origCodes starts ends in0 out0 m (j + 1) hCodes hS hE hI hO g critCount
    else
      have hjI : j.toNat < in0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      have hjO : j.toNat < out0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let in2Val := in0.uget j hjI
      let out2Val := out0.uget j hjO
      let i2 := origCodes.uget j hjC - 1
      let crit1 := out1Val > in2Val - critical && out1Val < in2Val + critical
      let crit2 := out2Val > in1MinusCrit && out2Val < in1PlusCrit
      if crit1 || crit2 then
        let (g, critCount) := if crit1 then (g.addDependencyU64 true i2 i1 1, critCount + 1) else (g, critCount)
        let (g, critCount) := if crit2 then (g.addDependencyU64 true i1 i2 1, critCount + 1) else (g, critCount)
        createDepsRowSimple11Chunked critical threshold tMax i1 start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
          origCodes starts ends in0 out0 m (j + 1) hCodes hS hE hI hO g critCount
      else
        let conf1 : UInt64 := if out1Val > in2Val - threshold && out1Val < in2Val + threshold then 1 else 0
        let conf2 : UInt64 := if out2Val > in1MinusThresh && out2Val < in1PlusThresh then 1 else 0
        let c1 : UInt64 := (if out1Val <= end2 && out1Val >= start2 then 1 else 0) +
          (if in2Val <= end1 && in2Val >= start1 then 1 else 0)
        let c2 : UInt64 := (if out2Val <= end1 && out2Val >= start1 then 1 else 0) +
          (if in1Val <= end2 && in1Val >= start2 then 1 else 0)
        let dv1 := conf1 + (c1 <<< 4)
        let dv2 := conf2 + (c2 <<< 4)
        let g := addRegularDependency g i1 i2 dv1 dv2
        createDepsRowSimple11Chunked critical threshold tMax i1 start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh
          origCodes starts ends in0 out0 m (j + 1) hCodes hS hE hI hO g critCount
  else (g, critCount)

private partial def createDepsRowsSimple11Chunked (critical threshold tMax : Float)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (m m1 i : USize)
    (hM1 : m1.toNat < m.toNat)
    (hCodes : m.toNat ≤ origCodes.size) (hS : m.toNat ≤ starts.size) (hE : m.toNat ≤ ends.size)
    (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size)
    (g : SegmentGraph) (critCount : Nat) : SegmentGraph × Nat :=
  if h : i < m1 then
    have hi : i.toNat < m.toNat := by have := USize.lt_iff_toNat_lt.mp h; omega
    have hiC : i.toNat < origCodes.size := by omega
    have hiS : i.toNat < starts.size := by omega
    have hiE : i.toNat < ends.size := by omega
    have hiI : i.toNat < in0.size := by omega
    have hiO : i.toNat < out0.size := by omega
    let i1 := origCodes.uget i hiC - 1
    let start1 := starts.uget i hiS
    let end1 := ends.uget i hiE
    let in1Val := in0.uget i hiI
    let out1Val := out0.uget i hiO
    let (g, critCount) := createDepsRowSimple11Chunked critical threshold tMax i1 start1 end1 in1Val out1Val
      (end1 + tMax) (start1 - tMax) (in1Val - critical) (in1Val + critical) (in1Val - threshold) (in1Val + threshold)
      origCodes starts ends in0 out0 m (i + 1) hCodes hS hE hI hO g critCount
    createDepsRowsSimple11Chunked critical threshold tMax origCodes starts ends in0 out0 m m1 (i + 1)
      hM1 hCodes hS hE hI hO g critCount
  else (g, critCount)

/-- Outer row loop for all-`(1, 1)` bounded layers; switches to chunked `SegmentGraph` only if
approaching `COLUMN_HEAD`. -/
private partial def createDepsRowsSimple11 (critical threshold tMax : Float)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (m m1 i : USize)
    (hM1 : m1.toNat < m.toNat)
    (hCodes : m.toNat ≤ origCodes.size) (hS : m.toNat ≤ starts.size) (hE : m.toNat ≤ ends.size)
    (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size)
    (g : SegmentGraph) (endsHead weightsHead : Array Nat) (critCount : UInt64) : SegmentGraph × Nat :=
  if h : i < m1 then
    if endsHead.size + 2 * (m.toNat - i.toNat) > COLUMN_HEAD then
      let g := g.installFlatHeads endsHead weightsHead
      createDepsRowsSimple11Chunked critical threshold tMax origCodes starts ends in0 out0 m m1 i
        hM1 hCodes hS hE hI hO g critCount.toNat
    else
      have hi : i.toNat < m.toNat := by have := USize.lt_iff_toNat_lt.mp h; omega
      have hiC : i.toNat < origCodes.size := by omega
      have hiS : i.toNat < starts.size := by omega
      have hiE : i.toNat < ends.size := by omega
      have hiI : i.toNat < in0.size := by omega
      have hiO : i.toNat < out0.size := by omega
      let s1Code := (origCodes.uget i hiC).toUInt64
      let s1CodeShift := s1Code <<< 31
      let start1 := starts.uget i hiS
      let end1 := ends.uget i hiE
      let in1Val := in0.uget i hiI
      let out1Val := out0.uget i hiO
      let ⟨endsHead, weightsHead, critCount⟩ :=
        createDepsRowSimple11 critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          (end1 + tMax) (start1 - tMax) (in1Val - critical) (in1Val + critical) (in1Val - threshold) (in1Val + threshold)
          origCodes in0 out0 m (i + 1) hCodes hI hO endsHead weightsHead critCount
      createDepsRowsSimple11 critical threshold tMax origCodes starts ends in0 out0 m m1 (i + 1)
        hM1 hCodes hS hE hI hO g endsHead weightsHead critCount
  else (g.installFlatHeads endsHead weightsHead, critCount.toNat)

/-- Mixed row loop when a layer contains some hyperedge or unbounded segments: uses the inline
`(1, 1)` fast path whenever both segments are `(1, 1)` bounded, and falls back to `conflictCount` /
`crossingCountU` for hyperedge segments, still pushing directly into `endsHead`/`weightsHead`. -/
private partial def createDepsRowMixed (segments : Array HyperEdgeSegment)
    (critical threshold tMax : Float) (s1Code s1CodeShift : UInt64)
    (start1 end1 in1Val out1Val end1PlusT start1MinusT : Float)
    (in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh : Float)
    (in1 out1 : FloatArray) (flag1 : UInt8)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (flags : ByteArray) (m j : USize)
    (hCodes : m.toNat ≤ origCodes.size) (hS : m.toNat ≤ starts.size) (hE : m.toNat ≤ ends.size)
    (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size) (hF : m.toNat ≤ flags.size)
    (endsHead weightsHead : Array Nat) (critCount : UInt64) : FlatDepsAcc :=
  if h : j < m then
    have hjS : j.toNat < starts.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    have hjE : j.toNat < ends.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    have hjF : j.toNat < flags.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let start2 := starts.uget j hjS
    let end2 := ends.uget j hjE
    let flag2 := flags.uget j hjF
    let bothBounded := (flag1 &&& 1 != 0) && (flag2 &&& 1 != 0)
    let sep := bothBounded && (
      if end1 < start2 then !(end1 > start2 - tMax) && !(start2 < end1PlusT)
      else end2 < start1 && !(end2 > start1MinusT) && !(start1 < end2 + tMax))
    if sep then
      createDepsRowMixed segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
        end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh in1 out1 flag1
        origCodes starts ends in0 out0 flags m (j + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
    else if flag1 == 3 && flag2 == 3 then
      have hjI : j.toNat < in0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      have hjO : j.toNat < out0.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let in2Val := in0.uget j hjI
      let out2Val := out0.uget j hjO
      let crit1 := out1Val > in2Val - critical && out1Val < in2Val + critical
      let crit2 := out2Val > in1MinusCrit && out2Val < in1PlusCrit
      if crit1 || crit2 then
        have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
        let s2Code := (origCodes.uget j hjC).toUInt64
        let (endsHead, weightsHead, critCount) :=
          if crit1 then (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        let (endsHead, weightsHead, critCount) :=
          if crit2 then (endsHead.push (s1CodeShift ||| s2Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        createDepsRowMixed segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh in1 out1 flag1
          origCodes starts ends in0 out0 flags m (j + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
      else
        let conf1 : UInt64 := if out1Val > in2Val - threshold && out1Val < in2Val + threshold then 1 else 0
        let conf2 : UInt64 := if out2Val > in1MinusThresh && out2Val < in1PlusThresh then 1 else 0
        let c1 : UInt64 := (if out1Val <= end2 && out1Val >= start2 then 1 else 0) +
          (if in2Val <= end1 && in2Val >= start1 then 1 else 0)
        let c2 : UInt64 := (if out2Val <= end1 && out2Val >= start1 then 1 else 0) +
          (if in1Val <= end2 && in1Val >= start2 then 1 else 0)
        let dv1 := conf1 + (c1 <<< 4)
        let dv2 := conf2 + (c2 <<< 4)
        let (endsHead, weightsHead) :=
          if dv1 < dv2 then
            have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
            let s2Code := (origCodes.uget j hjC).toUInt64
            (endsHead.push (s1CodeShift ||| s2Code).toNat, weightsHead.push ((dv2 - dv1) <<< 2).toNat)
          else if dv1 > dv2 then
            have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
            let s2Code := (origCodes.uget j hjC).toUInt64
            (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat, weightsHead.push ((dv1 - dv2) <<< 2).toNat)
          else if dv1 > 0 then
            have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
            let s2Code := (origCodes.uget j hjC).toUInt64
            ((endsHead.push (s1CodeShift ||| s2Code).toNat).push ((s2Code <<< 31) ||| s1Code).toNat,
              (weightsHead.push 0).push 0)
          else (endsHead, weightsHead)
        createDepsRowMixed segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh in1 out1 flag1
          origCodes starts ends in0 out0 flags m (j + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
    else
      have hjC : j.toNat < origCodes.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let orig2Code := origCodes.uget j hjC
      let he2 := segments[orig2Code - 1]!
      let in2 := he2.incomingConnectionCoordinates
      let out2 := he2.outgoingConnectionCoordinates
      let conflicts1 := conflictCount critical threshold out1 in2
      let conflicts2 := conflictCount critical threshold out2 in1
      let crit1 := conflicts1 == CRITICAL_CONFLICTS
      let crit2 := conflicts2 == CRITICAL_CONFLICTS
      let s2Code := orig2Code.toUInt64
      if crit1 || crit2 then
        let (endsHead, weightsHead, critCount) :=
          if crit1 then (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        let (endsHead, weightsHead, critCount) :=
          if crit2 then (endsHead.push (s1CodeShift ||| s2Code).toNat, weightsHead.push 5, critCount + 1)
          else (endsHead, weightsHead, critCount)
        createDepsRowMixed segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh in1 out1 flag1
          origCodes starts ends in0 out0 flags m (j + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
      else
        let crossings1 := crossingCountU out1 start2 end2 0 0 + crossingCountU in2 start1 end1 0 0
        let crossings2 := crossingCountU out2 start1 end1 0 0 + crossingCountU in1 start2 end2 0 0
        let dv1 := CONFLICT_PENALTY_U64 * conflicts1 + CROSSING_PENALTY_U64 * crossings1
        let dv2 := CONFLICT_PENALTY_U64 * conflicts2 + CROSSING_PENALTY_U64 * crossings2
        let (endsHead, weightsHead) :=
          if dv1 < dv2 then
            (endsHead.push (s1CodeShift ||| s2Code).toNat, weightsHead.push ((dv2 - dv1) <<< 2).toNat)
          else if dv1 > dv2 then
            (endsHead.push ((s2Code <<< 31) ||| s1Code).toNat, weightsHead.push ((dv1 - dv2) <<< 2).toNat)
          else if dv1 > 0 then
            ((endsHead.push (s1CodeShift ||| s2Code).toNat).push ((s2Code <<< 31) ||| s1Code).toNat,
              (weightsHead.push 0).push 0)
          else (endsHead, weightsHead)
        createDepsRowMixed segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          end1PlusT start1MinusT in1MinusCrit in1PlusCrit in1MinusThresh in1PlusThresh in1 out1 flag1
          origCodes starts ends in0 out0 flags m (j + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
  else ⟨endsHead, weightsHead, critCount⟩

private partial def createDepsRowsMixed (critical threshold tMax : Float)
    (origCodes : Array Nat) (starts ends in0 out0 : FloatArray) (flags : ByteArray) (m m1 i : USize)
    (hM1 : m1.toNat < m.toNat)
    (hCodes : m.toNat ≤ origCodes.size) (hS : m.toNat ≤ starts.size) (hE : m.toNat ≤ ends.size)
    (hI : m.toNat ≤ in0.size) (hO : m.toNat ≤ out0.size) (hF : m.toNat ≤ flags.size)
    (g : SegmentGraph) (endsHead weightsHead : Array Nat) (critCount : UInt64) : SegmentGraph × Nat :=
  if h : i < m1 then
    if endsHead.size + 2 * (m.toNat - i.toNat) > COLUMN_HEAD then
      let g := g.installFlatHeads endsHead weightsHead
      let orig1 := origCodes[i.toNat]! - 1
      let g := createDependenciesRows critical threshold g.segments.size orig1 g
      (g, (countCriticalFrom g 0 0).toNat)
    else
      have hi : i.toNat < m.toNat := by have := USize.lt_iff_toNat_lt.mp h; omega
      have hiC : i.toNat < origCodes.size := by omega
      have hiS : i.toNat < starts.size := by omega
      have hiE : i.toNat < ends.size := by omega
      have hiI : i.toNat < in0.size := by omega
      have hiO : i.toNat < out0.size := by omega
      have hiF : i.toNat < flags.size := by omega
      let orig1Code := origCodes.uget i hiC
      let s1Code := orig1Code.toUInt64
      let s1CodeShift := s1Code <<< 31
      let start1 := starts.uget i hiS
      let end1 := ends.uget i hiE
      let in1Val := in0.uget i hiI
      let out1Val := out0.uget i hiO
      let flag1 := flags.uget i hiF
      let he1 := g.segment (orig1Code - 1)
      let ⟨endsHead, weightsHead, critCount⟩ :=
        createDepsRowMixed g.segments critical threshold tMax s1Code s1CodeShift start1 end1 in1Val out1Val
          (end1 + tMax) (start1 - tMax) (in1Val - critical) (in1Val + critical) (in1Val - threshold) (in1Val + threshold)
          he1.incomingConnectionCoordinates he1.outgoingConnectionCoordinates flag1
          origCodes starts ends in0 out0 flags m (i + 1) hCodes hS hE hI hO hF endsHead weightsHead critCount
      createDepsRowsMixed critical threshold tMax origCodes starts ends in0 out0 flags m m1 (i + 1)
        hM1 hCodes hS hE hI hO hF g endsHead weightsHead critCount
  else (g.installFlatHeads endsHead weightsHead, critCount.toNat)

/-- Fast pairwise dependency creation for `routeEdges`; returns the updated `SegmentGraph` and the
number of critical dependencies created. -/
private def createAllDependencies (critical threshold : Float) (g : SegmentGraph) : SegmentGraph × Nat :=
  let n := g.segments.size
  if n < 2 then (g, 0)
  else if !g.linksBuilt && g.deps.count == 0 && n < 1073741824 &&
      critical >= fl0p0 && threshold >= fl0p0 && critical.isFinite && threshold.isFinite then
    let act := extractActiveLoop g.segments 0 (Array.emptyWithCapacity n) (FloatArray.emptyWithCapacity n)
      (FloatArray.emptyWithCapacity n) (FloatArray.emptyWithCapacity n) (FloatArray.emptyWithCapacity n)
      (ByteArray.emptyWithCapacity n) true
    let m := act.origCodes.size
    if m < 2 then (g, 0)
    else
      let mU := m.toUSize
      let m1U := (m - 1).toUSize
      let tMax := if critical >= threshold then critical else threshold
      let initCap := min (m * 4) 4096
      if hArr : m1U.toNat < mU.toNat ∧ mU.toNat ≤ act.origCodes.size ∧ mU.toNat ≤ act.starts.size ∧
          mU.toNat ≤ act.ends.size ∧ mU.toNat ≤ act.in0.size ∧ mU.toNat ≤ act.out0.size ∧
          mU.toNat ≤ act.flags.size then
        if act.allSimple11 then
          createDepsRowsSimple11 critical threshold tMax act.origCodes act.starts act.ends act.in0 act.out0
            mU m1U 0 hArr.1 hArr.2.1 hArr.2.2.1 hArr.2.2.2.1 hArr.2.2.2.2.1 hArr.2.2.2.2.2.1 g
            (Array.emptyWithCapacity initCap) (Array.emptyWithCapacity initCap) 0
        else
          createDepsRowsMixed critical threshold tMax act.origCodes act.starts act.ends act.in0 act.out0 act.flags
            mU m1U 0 hArr.1 hArr.2.1 hArr.2.2.1 hArr.2.2.2.1 hArr.2.2.2.2.1 hArr.2.2.2.2.2.1 hArr.2.2.2.2.2.2 g
            (Array.emptyWithCapacity initCap) (Array.emptyWithCapacity initCap) 0
      else
        let g := createDependenciesRows critical threshold n 0 g
        (g, (countCriticalFrom g 0 0).toNat)
  else
    let g := createDependenciesRows critical threshold n 0 g
    (g, (countCriticalFrom g 0 0).toNat)

/-- Rust `f64::total_cmp` as an unsigned key: the bit pattern with the sign bit flipped for
non-negative values and all bits flipped for negative ones (NaNs ordered by sign and payload). -/
@[inline] private def totalOrderKey (x : Float) : UInt64 :=
  let bits := x.toBits
  if bits >>> 63 != 0 then ~~~bits else bits ^^^ 0x8000000000000000

/-- Merges the sorted runs `src[i:mid]` and `src[j:hi]` into `dst[k:hi]` (by `totalOrderKey`, left run
first on ties). -/
private partial def mergeRuns (src dst : FloatArray) (i j k mid hi : Nat) : FloatArray :=
  if k < hi then
    if i < mid && (j >= hi || totalOrderKey src[i]! <= totalOrderKey src[j]!) then
      mergeRuns src (dst.set! k src[i]!) (i + 1) j (k + 1) mid hi
    else
      mergeRuns src (dst.set! k src[j]!) i (j + 1) (k + 1) mid hi
  else dst

/-- One bottom-up merge pass with run width `width`, from offset `lo` on. -/
private partial def mergePass (src dst : FloatArray) (width lo : Nat) : FloatArray :=
  if lo < src.size then
    let mid := min (lo + width) src.size
    let hi := min (lo + 2 * width) src.size
    mergePass src (mergeRuns src dst lo mid lo mid hi) width hi
  else dst

/-- Bottom-up merge sort; the two buffers alternate between passes. -/
private partial def mergeSortLoop (src dst : FloatArray) (width : Nat) : FloatArray :=
  if width < src.size then
    let dst := mergePass src dst width 0
    mergeSortLoop dst src (2 * width)
  else src

/-- Sorts by `f64::total_cmp` (stable merge sort; elements with equal keys have the same bit pattern
anyway, so every correct sort gives this array). -/
private def sortTotal (xs : FloatArray) : FloatArray :=
  mergeSortLoop xs (FloatArray.mk (Array.replicate xs.size 0.0)) 1

/-- Scan of `minimumDifference` over the sorted `sorted[k:]` (`prev` = last distinct value, `distinct`
= number of distinct values so far): skips bit-identical duplicates (Rust `dedup_by`), returns `NaN` at
the first `NaN` gap, else the minimum gap (`f64::MAX` with fewer than two distinct values). -/
private partial def minimumGapFrom (sorted : FloatArray) (k : Nat) (prev : Float) (distinct : Nat) (minDifference : Float) :
    Float :=
  if h : k < sorted.size then
    let x := sorted[k]
    if x.toBits == prev.toBits then minimumGapFrom sorted (k + 1) prev distinct minDifference
    else
      let diff := x - prev
      if diff != diff then Float.nan
      else minimumGapFrom sorted (k + 1) x (distinct + 1) (if diff < minDifference then diff else minDifference)
  else if distinct < 2 then Float.maxValue else minDifference

/-- `minimumDifference` of a `FloatArray`. -/
private def minimumDifferenceOf (numbers : FloatArray) : Float :=
  if numbers.size < 2 then Float.maxValue
  else
    let sorted := sortTotal numbers
    minimumGapFrom sorted 1 sorted[0]! 1 Float.maxValue

/-- `minimumDifference(numbers)`: the smallest gap between distinct values (sorted with `total_cmp`,
duplicates by bit pattern removed); `f64::MAX` for fewer than two values, `NaN` if a gap is `NaN`. -/
def minimumDifference (numbers : Array Float) : Float :=
  minimumDifferenceOf (numbers.foldl (·.push ·) (FloatArray.emptyWithCapacity numbers.size))

/-- Appends `xs[k:]` onto `acc`. -/
private partial def appendFloatArray (xs : FloatArray) (k : Nat) (acc : FloatArray) : FloatArray :=
  if h : k < xs.size then appendFloatArray xs (k + 1) (acc.push xs[k]) else acc

/-- All incoming (`incoming`) or outgoing connection coordinates of the segments. -/
private def collectCoordinates (g : SegmentGraph) (incoming : Bool) : FloatArray :=
  g.segments.foldl (init := FloatArray.emptyWithCapacity (2 * g.segments.size)) fun acc seg =>
    appendFloatArray (if incoming then seg.incomingConnectionCoordinates else seg.outgoingConnectionCoordinates) 0 acc

/-- `minimumHorizontalSegmentDistance(edgeSegments)`: the smaller of the minimum differences of all
incoming and of all outgoing connection coordinates (Java `Math.min`). -/
def minimumHorizontalSegmentDistance (g : SegmentGraph) : Float :=
  javaMin (minimumDifferenceOf (collectCoordinates g true)) (minimumDifferenceOf (collectCoordinates g false))

/-- `createHyperEdgeSegments(nodes, portSide, hyperEdges, portToHyperEdgeSegmentMap)`: a new segment for
every output port on `portSide` (node order, port order) that is not part of a segment yet. -/
def createHyperEdgeSegments (gen : OrthogonalRoutingGenerator) (a : LGraphArena) (nodes : Array LNodeId)
    (portSide : PortSide) (g : SegmentGraph) (portMap : Std.HashMap LPortId Nat) :
    SegmentGraph × Std.HashMap LPortId Nat := Id.run do
  let mut g := g
  let mut portMap := portMap
  for node in nodes do
    for port in a.nodePortsByTypeAndSide node .output portSide do
      if !portMap.contains port then
        let index := g.segments.size
        let (segment, m) := HyperEdgeSegment.addPortPositions a index (HyperEdgeSegment.new gen.routingDirection) port portMap
        g := g.pushSegment segment
        portMap := m
  return (g, portMap)

/-- Number of ports of `nodes` (capacity hint of the port map). -/
private def portCount (a : LGraphArena) (nodes : Array LNodeId) : Nat :=
  nodes.foldl (fun acc n => acc + (a.node n).ports.size) 0

/-- The splitter with this generator's callbacks (Java `new HyperEdgeSegmentSplitter(this)`). -/
def splitter (gen : OrthogonalRoutingGenerator) : HyperEdgeSegmentSplitter :=
  { createDependency := gen.createDependency, countCrossings := countCrossings }

/-- `breakCriticalCycles(edgeSegments, random)`: splits segments to resolve the critical cycles. -/
def breakCriticalCycles (gen : OrthogonalRoutingGenerator) (g : SegmentGraph) (random : Random) : SegmentGraph × Random :=
  let (cycleDependencies, g, random) := HyperEdgeCycleDetector.detectCycles g true random
  (gen.splitter.splitSegments cycleDependencies g gen.criticalConflictThreshold, random)

/-- `breakNonCriticalCycles(edgeSegments, random)` (public static; also used by the self-loop
`RoutingSlotAssigner`): removes the zero-weight and reverses the other dependencies closing cycles,
and materializes the segment dependency lists for external callers. -/
def breakNonCriticalCycles (g : SegmentGraph) (random : Random) : SegmentGraph × Random :=
  let (cycleDependencies, g, random) := HyperEdgeCycleDetector.detectCycles g false random
  let g := g.ensureLinks
  let g := cycleDependencies.foldl (init := g) fun g d =>
    if g.depWeight d == 0 then g.removeDependency d else g.reverseDependency d
  (g.materializeSegmentDeps, random)

/-- Internal variant of `breakNonCriticalCycles` for `routeEdges`: when the graph is still in
append-only mode (`linksBuilt = false`), clears/swaps dependency ends in O(1) without materializing
doubly-linked lists or per-segment arrays (the subsequent `topologicalNumbering` is order-independent). -/
private def breakNonCriticalCyclesInternal (g : SegmentGraph) (random : Random) : SegmentGraph × Random :=
  let (cycleDependencies, g, random) := HyperEdgeCycleDetector.detectCycles g false random
  let g := cycleDependencies.foldl (init := g) fun g d =>
    if g.depWeight d == 0 then g.removeDependencyFast d else g.reverseDependencyFast d
  (g, random)

/-- Working arrays of `topologicalNumbering` (per segment index) and its FIFO queue. -/
private structure Numbering where
  /-- `routing_slot`. -/
  slot : Array Int
  /-- `in_weight`. -/
  inWeight : Array Int
  /-- `out_weight`. -/
  outWeight : Array Int
  /-- The queue (`head` = front). -/
  queue : Array Nat
  head : Nat := 0
  /-- `max_rank`. -/
  maxRank : Int := -1

/-- The arrays one step of `topologicalNumbering` changes (built once per dequeued segment). -/
private structure NumberingStep where
  slot : Array Int
  weight : Array Int
  queue : Array Nat
  maxRank : Int
  deriving Inhabited

/-- First pass over the outgoing dependencies `deps[k:]` of a dequeued source with slot `nodeSlot`:
every target gets at least slot `nodeSlot + 1` and becomes a source when its last incoming dependency
is processed (`weight` = the in-weights). The changed arrays are parameters, so a step does not
rebuild `Numbering`. -/
private partial def numberTargets (g : SegmentGraph) (deps : Array Nat) (nodeSlot : Int) (k : Nat)
    (slots weight : Array Int) (queue : Array Nat) (maxRank : Int) : NumberingStep :=
  if h : k < deps.size then
    let targetCode := g.depTargetCode deps[k]
    if targetCode != 0 then
      let target := targetCode - 1
      let newSlot := nodeSlot + 1
      let current := slots[target]!
      let slot := if current < newSlot then newSlot else current
      let inWeight := weight[target]! - 1
      let queue := if inWeight == 0 then queue.push target else queue
      numberTargets g deps nodeSlot (k + 1) (slots.set! target slot) (weight.set! target inWeight) queue
        (max maxRank slot)
    else numberTargets g deps nodeSlot (k + 1) slots weight queue maxRank
  else ⟨slots, weight, queue, maxRank⟩

/-- Longest-path numbering from the queued sources. -/
private partial def numberFromSources (g : SegmentGraph) (outLists : Array (Array Nat)) (st : Numbering) : Numbering :=
  match st with
  | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
    if h : head < queue.size then
      let node := queue[head]
      let nodeSlot := slots[node]!
      let ⟨slots, inWeight, queue, maxRank⟩ :=
        numberTargets g outLists[node]! nodeSlot 0 slots inWeight queue maxRank
      numberFromSources g outLists ⟨slots, inWeight, outWeight, queue, head + 1, maxRank⟩
    else ⟨slots, inWeight, outWeight, queue, head, maxRank⟩

/-- Second pass over the incoming dependencies `deps[k:]` of a dequeued rightward target with slot
`nodeSlot`: sources without incoming connections are pulled to at most slot `nodeSlot - 1` and queued
when their last outgoing dependency is processed (`weight` = the out-weights). -/
private partial def pullSources (g : SegmentGraph) (deps : Array Nat) (nodeSlot : Int) (k : Nat)
    (slots weight : Array Int) (queue : Array Nat) : NumberingStep :=
  if h : k < deps.size then
    let sourceCode := g.depSourceCode deps[k]
    if sourceCode != 0 && (g.segment (sourceCode - 1)).incomingConnectionCoordinates.isEmpty then
      let source := sourceCode - 1
      let newSlot := nodeSlot - 1
      let current := slots[source]!
      let slot := if current > newSlot then newSlot else current
      let outWeight := weight[source]! - 1
      let queue := if outWeight == 0 then queue.push source else queue
      pullSources g deps nodeSlot (k + 1) (slots.set! source slot) (weight.set! source outWeight) queue
    else pullSources g deps nodeSlot (k + 1) slots weight queue
  else ⟨slots, weight, queue, 0⟩

/-- Pulls the predecessors of the queued rightward targets. -/
private partial def pullFromTargets (g : SegmentGraph) (inLists : Array (Array Nat)) (st : Numbering) : Numbering :=
  match st with
  | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
    if h : head < queue.size then
      let node := queue[head]
      let nodeSlot := slots[node]!
      let ⟨slots, outWeight, queue, _⟩ :=
        pullSources g inLists[node]! nodeSlot 0 slots outWeight queue
      pullFromTargets g inLists ⟨slots, inWeight, outWeight, queue, head + 1, maxRank⟩
    else ⟨slots, inWeight, outWeight, queue, head, maxRank⟩

/-- Stores the routing slots and weights of `topologicalNumbering` in the segments `i, i + 1, …`. -/
private partial def writeNumbering (segments : Array HyperEdgeSegment) (st : Numbering) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeNumbering (segments.modify i (HyperEdgeSegment.setNumberingData st.slot[i]! st.inWeight[i]! st.outWeight[i]!))
      st (i + 1)
  else segments

/-! ### Fast `topologicalNumbering` on flat `endsHead` + packed CSR (`Array Nat`)

When `g.deps.endsRest.isEmpty` (fewer than `2^20 - 2` dependencies) and every segment starts with
`routingSlot ≥ 0` (always true in `routeEdges`, where slots start at `0`), slots and weights are
unboxed `Nat`s and the dependency graph is scanned once linearly from `endsHead` into contiguous
`outTargets` / `inPullSources` CSR arrays (no per-segment heap arrays, no `endsHead` indirection
inside the BFS loops). `maxRankPlus1` represents `maxRank + 1` (`0` = `-1`). -/

private structure NumberingNatStep where
  slot : Array Nat
  weight : Array Nat
  queue : Array Nat
  maxRankPlus1 : UInt64
  deriving Inhabited

private structure NumberingCounts where
  inWeights : Array Nat
  outWeights : Array Nat
  outEdgeDeg : Array Nat
  inPullDeg : Array Nat
  deriving Inhabited

private partial def makeNoInCoords (segments : Array HyperEdgeSegment) (i : Nat) (acc : ByteArray) (hasAny : Bool) :
    ByteArray × Bool :=
  if h : i < segments.size then
    if segments[i].incomingConnectionCoordinates.isEmpty then
      makeNoInCoords segments (i + 1) (acc.push 1) true
    else
      makeNoInCoords segments (i + 1) (acc.push 0) hasAny
  else (acc, hasAny)

/-- Fast 2-array edge counter when no segment lacks incoming coordinates: packs `(outW << 21) | outDeg`
into `outWD` (guaranteed `< 2^42` since `m ≤ COLUMN_HEAD < 2^20`), halving per-edge updates from 4 to 2. -/
private partial def countNumberingEdgesSimple (endsHead : Array Nat) (n m d : USize)
    (hEnds : m.toNat ≤ endsHead.size) (inW outWD : Array Nat)
    (hInW : inW.size = n.toNat) (hOutWD : outWD.size = n.toNat) : Array Nat × Array Nat :=
  if h : d < m then
    have hd : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsHead.uget d hd).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    if hBoth : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
      have hs : s.toNat < outWD.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
      have ht : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
      let inW := inW.uset t ((inW.uget t ht).toUInt64 + 1).toNat ht
      let outWD := outWD.uset s ((outWD.uget s hs).toUInt64 + 0x200001).toNat hs
      have hInW' : inW.size = n.toNat := by simp [inW, hInW]
      have hOutWD' : outWD.size = n.toNat := by simp [outWD, hOutWD]
      countNumberingEdgesSimple endsHead n m (d + 1) hEnds inW outWD hInW' hOutWD'
    else
      let inW := if hT : tCode != 0 ∧ t < n then
          have ht : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hT.2; omega
          inW.uset t ((inW.uget t ht).toUInt64 + 1).toNat ht
        else inW
      have hInW' : inW.size = n.toNat := by dsimp only [inW]; split <;> simp [hInW]
      let outWD := if hS : sCode != 0 ∧ s < n then
          have hs : s.toNat < outWD.size := by have := USize.lt_iff_toNat_lt.mp hS.2; omega
          outWD.uset s ((outWD.uget s hs).toUInt64 + 0x200000).toNat hs
        else outWD
      have hOutWD' : outWD.size = n.toNat := by dsimp only [outWD]; split <;> simp [hOutWD]
      countNumberingEdgesSimple endsHead n m (d + 1) hEnds inW outWD hInW' hOutWD'
  else (inW, outWD)

private partial def unpackOutWDAndSources (inW outWD : Array Nat) (n i totOut : Nat)
    (outW outOff sources : Array Nat) : Array Nat × Array Nat × Array Nat × Nat :=
  if i < n then
    let packed := outWD[i]!.toUInt64
    let oW := (packed >>> 21).toNat
    let oD := (packed &&& 0x1FFFFF).toNat
    let sources := if inW[i]! == 0 then sources.push i else sources
    unpackOutWDAndSources inW outWD n (i + 1) (totOut + oD) (outW.push oW) (outOff.push totOut) sources
  else (outW, outOff.push totOut, sources, totOut)

private partial def scatterNumberingCSRSimple (endsHead : Array Nat) (n m d totalOut : USize)
    (hEnds : m.toNat ≤ endsHead.size) (outCur outTargets : Array Nat)
    (hCur : n.toNat ≤ outCur.size) (hTgt : outTargets.size = totalOut.toNat) : Array Nat :=
  if h : d < m then
    have hd : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsHead.uget d hd).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
      have hs : s.toNat < outCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
      let pOutU := (outCur.uget s hs).toUInt64
      let pOut := pOutU.toUSize
      let outTargets := if hp : pOut < totalOut then
          have hp' : pOut.toNat < outTargets.size := by have := USize.lt_iff_toNat_lt.mp hp; omega
          outTargets.uset pOut t.toNat hp'
        else outTargets
      have hTgt' : outTargets.size = totalOut.toNat := by dsimp only [outTargets]; split <;> simp [hTgt]
      let outCur := outCur.uset s (pOutU + 1).toNat hs
      have hCur' : n.toNat ≤ outCur.size := by simp [outCur, hCur]
      scatterNumberingCSRSimple endsHead n m (d + 1) totalOut hEnds outCur outTargets hCur' hTgt'
    else scatterNumberingCSRSimple endsHead n m (d + 1) totalOut hEnds outCur outTargets hCur hTgt
  else outTargets

private partial def countNumberingEdges (endsHead : Array Nat) (noInCoords : ByteArray) (n m d : USize)
    (hEnds : m.toNat ≤ endsHead.size) (hNoIn : noInCoords.size = n.toNat)
    (inW outW outDeg inPullDeg : Array Nat)
    (hInW : inW.size = n.toNat) (hOutW : outW.size = n.toNat)
    (hOutD : outDeg.size = n.toNat) (hInP : inPullDeg.size = n.toNat) : NumberingCounts :=
  if h : d < m then
    have hd : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsHead.uget d hd).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    let inW := if hT : tCode != 0 ∧ t < n then
        have ht : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hT.2; omega
        inW.uset t ((inW.uget t ht).toUInt64 + 1).toNat ht
      else inW
    have hInW' : inW.size = n.toNat := by dsimp only [inW]; split <;> simp [hInW]
    let outW := if hS : sCode != 0 ∧ s < n then
        have hs : s.toNat < outW.size := by have := USize.lt_iff_toNat_lt.mp hS.2; omega
        outW.uset s ((outW.uget s hs).toUInt64 + 1).toNat hs
      else outW
    have hOutW' : outW.size = n.toNat := by dsimp only [outW]; split <;> simp [hOutW]
    let outDeg := if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        have hs : s.toNat < outDeg.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
        outDeg.uset s ((outDeg.uget s hs).toUInt64 + 1).toNat hs
      else outDeg
    have hOutD' : outDeg.size = n.toNat := by dsimp only [outDeg]; split <;> simp [hOutD]
    let inPullDeg := if hP : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        have hs : s.toNat < noInCoords.size := by have := USize.lt_iff_toNat_lt.mp hP.2.1; omega
        if noInCoords.uget s hs != 0 then
          have ht : t.toNat < inPullDeg.size := by have := USize.lt_iff_toNat_lt.mp hP.2.2.2; omega
          inPullDeg.uset t ((inPullDeg.uget t ht).toUInt64 + 1).toNat ht
        else inPullDeg
      else inPullDeg
    have hInP' : inPullDeg.size = n.toNat := by
      dsimp only [inPullDeg]
      split
      · split <;> simp [hInP]
      · exact hInP
    countNumberingEdges endsHead noInCoords n m (d + 1) hEnds hNoIn inW outW outDeg inPullDeg hInW' hOutW' hOutD' hInP'
  else ⟨inW, outW, outDeg, inPullDeg⟩

private partial def prefixSumLoop (counts : Array Nat) (i total : Nat) (acc : Array Nat) : Array Nat × Nat :=
  if h : i < counts.size then
    prefixSumLoop counts (i + 1) (total + counts[i]) (acc.push total)
  else (acc.push total, total)

private partial def scatterNumberingCSR (endsHead : Array Nat) (noInCoords : ByteArray) (n m d : USize)
    (hEnds : m.toNat ≤ endsHead.size) (hNoIn : noInCoords.size = n.toNat)
    (outCur inCur outTargets inPullSources : Array Nat) : Array Nat × Array Nat :=
  if h : d < m then
    have hd : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsHead.uget d hd).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
      let pOut := outCur[s.toNat]!
      let outTargets := outTargets.set! pOut t.toNat
      let outCur := outCur.set! s.toNat (pOut + 1)
      have hs : s.toNat < noInCoords.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
      let (inCur, inPullSources) :=
        if noInCoords.uget s hs != 0 then
          let pIn := inCur[t.toNat]!
          (inCur.set! t.toNat (pIn + 1), inPullSources.set! pIn s.toNat)
        else (inCur, inPullSources)
      scatterNumberingCSR endsHead noInCoords n m (d + 1) hEnds hNoIn outCur inCur outTargets inPullSources
    else scatterNumberingCSR endsHead noInCoords n m (d + 1) hEnds hNoIn outCur inCur outTargets inPullSources
  else (outTargets, inPullSources)

private partial def numberTargetsCSR (outTargets : Array Nat) (k stop : USize) (hStop : stop.toNat ≤ outTargets.size)
    (n : USize) (newSlotU : UInt64) (slots weight queue : Array Nat)
    (hS : slots.size = n.toNat) (hW : weight.size = n.toNat) (maxRankPlus1 : UInt64) : NumberingNatStep :=
  if h : k < stop then
    have hk : k.toNat < outTargets.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let target := (outTargets.uget k hk).toUSize
    if hT : target < n then
      have htS : target.toNat < slots.size := by have := USize.lt_iff_toNat_lt.mp hT; omega
      have htW : target.toNat < weight.size := by have := USize.lt_iff_toNat_lt.mp hT; omega
      let current := (slots.uget target htS).toUInt64
      let slotU := if current < newSlotU then newSlotU else current
      let slots := if current < newSlotU then slots.uset target newSlotU.toNat htS else slots
      have hS' : slots.size = n.toNat := by dsimp only [slots]; split <;> simp [hS]
      let inW := (weight.uget target htW).toUInt64 - 1
      let weight := weight.uset target inW.toNat htW
      have hW' : weight.size = n.toNat := by simp [weight, hW]
      let queue := if inW == 0 then queue.push target.toNat else queue
      let mr := if slotU + 1 > maxRankPlus1 then slotU + 1 else maxRankPlus1
      numberTargetsCSR outTargets (k + 1) stop hStop n newSlotU slots weight queue hS' hW' mr
    else numberTargetsCSR outTargets (k + 1) stop hStop n newSlotU slots weight queue hS hW maxRankPlus1
  else ⟨slots, weight, queue, maxRankPlus1⟩

private partial def numberFromSourcesCSR (outOff outTargets : Array Nat) (n : USize)
    (slots inWeight queue : Array Nat) (head : Nat) (maxRankPlus1 : UInt64) : Array Nat × Array Nat × Nat :=
  if h : head < queue.size then
    let node := queue[head]
    let newSlotU := slots[node]!.toUInt64 + 1
    let k0 := outOff[node]!.toUSize
    let k1 := outOff[node + 1]!.toUSize
    if hStop : k1.toNat ≤ outTargets.size ∧ slots.size = n.toNat ∧ inWeight.size = n.toNat then
      let ⟨slots, inWeight, queue, maxRankPlus1⟩ :=
        numberTargetsCSR outTargets k0 k1 hStop.1 n newSlotU slots inWeight queue hStop.2.1 hStop.2.2 maxRankPlus1
      numberFromSourcesCSR outOff outTargets n slots inWeight queue (head + 1) maxRankPlus1
    else (slots, inWeight, maxRankPlus1.toNat)
  else (slots, inWeight, maxRankPlus1.toNat)

private partial def pullSourcesCSR (inPullSources : Array Nat) (k stop : USize) (hStop : stop.toNat ≤ inPullSources.size)
    (n : USize) (nodeSlot : Nat) (slots weight queue : Array Nat)
    (hS : slots.size = n.toNat) (hW : weight.size = n.toNat) : Option NumberingNatStep :=
  if h : k < stop then
    if nodeSlot == 0 then none
    else
      have hk : k.toNat < inPullSources.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let source := (inPullSources.uget k hk).toUSize
      if hSrc : source < n then
        have hsS : source.toNat < slots.size := by have := USize.lt_iff_toNat_lt.mp hSrc; omega
        have hsW : source.toNat < weight.size := by have := USize.lt_iff_toNat_lt.mp hSrc; omega
        let newSlot := nodeSlot - 1
        let current := slots.uget source hsS
        let slot := if current > newSlot then newSlot else current
        let outW := weight.uget source hsW - 1
        let queue := if outW == 0 then queue.push source.toNat else queue
        let slots := slots.uset source slot hsS
        let weight := weight.uset source outW hsW
        have hS' : slots.size = n.toNat := by simp [slots, hS]
        have hW' : weight.size = n.toNat := by simp [weight, hW]
        pullSourcesCSR inPullSources (k + 1) stop hStop n nodeSlot slots weight queue hS' hW'
      else pullSourcesCSR inPullSources (k + 1) stop hStop n nodeSlot slots weight queue hS hW
  else some ⟨slots, weight, queue, 0⟩

private partial def pullFromTargetsCSR (inOff inPullSources : Array Nat) (n : USize)
    (slots outWeight queue : Array Nat) (head : Nat) : Option (Array Nat × Array Nat) :=
  if h : head < queue.size then
    let node := queue[head]
    let nodeSlot := slots[node]!
    let k0 := inOff[node]!.toUSize
    let k1 := inOff[node + 1]!.toUSize
    if hStop : k1.toNat ≤ inPullSources.size ∧ slots.size = n.toNat ∧ outWeight.size = n.toNat then
      match pullSourcesCSR inPullSources k0 k1 hStop.1 n nodeSlot slots outWeight queue hStop.2.1 hStop.2.2 with
      | some ⟨slots, outWeight, queue, _⟩ => pullFromTargetsCSR inOff inPullSources n slots outWeight queue (head + 1)
      | none => none
    else some (slots, outWeight)
  else some (slots, outWeight)

private partial def collectNumberingQueues (inW outW : Array Nat) (noInCoords : ByteArray) (n i : Nat)
    (sources rightward : Array Nat) : Array Nat × Array Nat :=
  if i < n then
    let sources := if inW[i]! == 0 then sources.push i else sources
    let rightward := if outW[i]! == 0 && noInCoords.get! i != 0 then rightward.push i else rightward
    collectNumberingQueues inW outW noInCoords n (i + 1) sources rightward
  else (sources, rightward)

private partial def writeNumberingNat (segments : Array HyperEdgeSegment) (slots inWeight outWeight : Array Nat) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeNumberingNat (segments.modify i (HyperEdgeSegment.setNumberingData (slots[i]! : Int) (inWeight[i]! : Int)
      (outWeight[i]! : Int))) slots inWeight outWeight (i + 1)
  else segments

private def topologicalNumberingRef (g : SegmentGraph) : SegmentGraph :=
  let n := g.segments.size
  let (outLists, inLists) := g.allOutgoingIncomingDeps
  let inWeights : Array Int := inLists.map fun ds => (ds.size : Int)
  let outWeights : Array Int := outLists.map fun ds => (ds.size : Int)
  -- both lists in segment order
  let sources := (Array.range n).filter fun i => inWeights[i]! == 0
  let rightwardTargets := (Array.range n).filter fun i =>
    outWeights[i]! == 0 && (g.segment i).incomingConnectionCoordinates.isEmpty
  let st := numberFromSources g outLists
    { slot := g.segments.map (·.routingSlot), inWeight := inWeights, outWeight := outWeights, queue := sources }
  let st := match st with
    | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
      if maxRank > -1 then
        let slots := rightwardTargets.foldl (init := slots) fun slots node => slots.set! node maxRank
        pullFromTargets g inLists ⟨slots, inWeight, outWeight, rightwardTargets, 0, maxRank⟩
      else ⟨slots, inWeight, outWeight, queue, head, maxRank⟩
  { g with segments := writeNumbering g.segments st 0 }

/-- `topologicalNumbering(segments)`: routing slots by longest path from the sources; afterwards the
segments with only outgoing connections and no outgoing dependencies ("rightward targets") are moved to
the highest slot and their predecessors without incoming connections pulled after them. Slots and
in/out weights are computed in local arrays and stored in the segments at the end. -/
def topologicalNumbering (g : SegmentGraph) : SegmentGraph :=
  let n := g.segments.size
  let m := g.deps.count
  let endsHead := g.deps.endsHead
  if g.deps.endsRest.isEmpty && m ≤ endsHead.size && n < 1073741824 && m < 2097152 &&
      g.segments.all (fun s => s.routingSlot ≥ 0) then
    let nU := n.toUSize
    let mU := m.toUSize
    let (noInCoords, hasAnyNoIn) := makeNoInCoords g.segments 0 (ByteArray.emptyWithCapacity n) false
    if hSizes : mU.toNat ≤ endsHead.size ∧ noInCoords.size = nU.toNat then
      if !hasAnyNoIn then
        let inW0 := Array.replicate nU.toNat 0
        let outWD0 := Array.replicate nU.toNat 0
        let (inWeights, outWD) :=
          countNumberingEdgesSimple endsHead nU mU 0 hSizes.1 inW0 outWD0 (by simp [inW0]) (by simp [outWD0])
        let (outWeights, outOff, sources, totalOut) :=
          unpackOutWDAndSources inWeights outWD n 0 0
            (Array.emptyWithCapacity n) (Array.emptyWithCapacity (n + 1)) #[]
        let totOutU := totalOut.toUSize
        if hOut : nU.toNat ≤ outOff.size ∧ totOutU.toNat = totalOut then
          let outTgt0 := Array.replicate totOutU.toNat 0
          let outTargets :=
            scatterNumberingCSRSimple endsHead nU mU 0 totOutU hSizes.1 outOff outTgt0 hOut.1 (by simp [outTgt0])
          let slots0 : Array Nat := g.segments.map fun s => s.routingSlot.toNat
          let (slots, inWeights, _) := numberFromSourcesCSR outOff outTargets nU slots0 inWeights sources 0 0
          { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
        else topologicalNumberingRef g
      else
        let inW0 := Array.replicate nU.toNat 0
        let outW0 := Array.replicate nU.toNat 0
        let outD0 := Array.replicate nU.toNat 0
        let inP0 := Array.replicate nU.toNat 0
        let ⟨inWeights, outWeights, outEdgeDeg, inPullDeg⟩ :=
          countNumberingEdges endsHead noInCoords nU mU 0 hSizes.1 hSizes.2 inW0 outW0 outD0 inP0
            (by simp [inW0]) (by simp [outW0]) (by simp [outD0]) (by simp [inP0])
        let (outOff, totalOut) := prefixSumLoop outEdgeDeg 0 0 (Array.emptyWithCapacity (n + 1))
        let (inOff, totalIn) := prefixSumLoop inPullDeg 0 0 (Array.emptyWithCapacity (n + 1))
        let (outTargets, inPullSources) :=
          scatterNumberingCSR endsHead noInCoords nU mU 0 hSizes.1 hSizes.2 outOff inOff
            (Array.replicate totalOut 0) (Array.replicate totalIn 0)
        let slots0 : Array Nat := g.segments.map fun s => s.routingSlot.toNat
        let (sources, rightwardTargets) := collectNumberingQueues inWeights outWeights noInCoords n 0 #[] #[]
        let (slots, inWeights, maxRankPlus1) := numberFromSourcesCSR outOff outTargets nU slots0 inWeights sources 0 0
        if maxRankPlus1 > 0 then
          let maxRank := maxRankPlus1 - 1
          let slots := rightwardTargets.foldl (init := slots) fun slots node => slots.set! node maxRank
          if totalIn == 0 then { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
          else
            match pullFromTargetsCSR inOff inPullSources nU slots outWeights rightwardTargets 0 with
            | some (slots, outWeights) => { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
            | none => topologicalNumberingRef g
        else { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
    else topologicalNumberingRef g
  else topologicalNumberingRef g

private structure AppliedCycles where
  endsHead : Array Nat
  inWeights : Array Nat
  outDeg : Array Nat
  deriving Inhabited

/-- Fused single pass for `routeEdges`: detects backward edges (`mark[s] > mark[t]`), zeroes
zero-weight cycles and reverses positive-weight cycles in place in `endsHead`, and counts post-cycle
`inWeights` and `outDeg` simultaneously (zero backward-pair collection/sorting, zero second scan,
and zero `weightsHead` reads on forward edges). -/
private partial def applyCyclesAndCount (weightsHead mark : Array Nat) (n m d : USize)
    (hWeights : m.toNat ≤ weightsHead.size) (hMark : mark.size = n.toNat)
    (endsHead inW outDeg : Array Nat)
    (hEnds : m.toNat ≤ endsHead.size) (hInW : inW.size = n.toNat) (hOutD : outDeg.size = n.toNat) :
    AppliedCycles :=
  if h : d < m then
    have hdE : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsHead.uget d hdE).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    if hBoth : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
      have hsM : s.toNat < mark.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
      have htM : t.toNat < mark.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
      if (mark.uget s hsM).toUInt64 > (mark.uget t htM).toUInt64 then
        have hdW : d.toNat < weightsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
        let wU := (weightsHead.uget d hdW).toUInt64
        if (wU >>> 2) == 0 then
          let endsHead := endsHead.uset d 0 hdE
          have hEnds' : m.toNat ≤ endsHead.size := by simp [endsHead, hEnds]
          applyCyclesAndCount weightsHead mark n m (d + 1) hWeights hMark endsHead inW outDeg hEnds' hInW hOutD
        else
          let endsHead := endsHead.uset d ((tCode <<< 31) ||| sCode).toNat hdE
          have hEnds' : m.toNat ≤ endsHead.size := by simp [endsHead, hEnds]
          have hsI : s.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
          have htO : t.toNat < outDeg.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
          let inW := inW.uset s ((inW.uget s hsI).toUInt64 + 1).toNat hsI
          let outDeg := outDeg.uset t ((outDeg.uget t htO).toUInt64 + 1).toNat htO
          have hInW' : inW.size = n.toNat := by simp [inW, hInW]
          have hOutD' : outDeg.size = n.toNat := by simp [outDeg, hOutD]
          applyCyclesAndCount weightsHead mark n m (d + 1) hWeights hMark endsHead inW outDeg hEnds' hInW' hOutD'
      else
        have htI : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
        have hsO : s.toNat < outDeg.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
        let inW := inW.uset t ((inW.uget t htI).toUInt64 + 1).toNat htI
        let outDeg := outDeg.uset s ((outDeg.uget s hsO).toUInt64 + 1).toNat hsO
        have hInW' : inW.size = n.toNat := by simp [inW, hInW]
        have hOutD' : outDeg.size = n.toNat := by simp [outDeg, hOutD]
        applyCyclesAndCount weightsHead mark n m (d + 1) hWeights hMark endsHead inW outDeg hEnds hInW' hOutD'
    else
      let inW := if hT : tCode != 0 ∧ t < n then
          have htI : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hT.2; omega
          inW.uset t ((inW.uget t htI).toUInt64 + 1).toNat htI
        else inW
      have hInW' : inW.size = n.toNat := by dsimp only [inW]; split <;> simp [hInW]
      applyCyclesAndCount weightsHead mark n m (d + 1) hWeights hMark endsHead inW outDeg hEnds hInW' hOutD
  else ⟨endsHead, inW, outDeg⟩

private partial def prefixSumAndSources (inW outDeg : Array Nat) (n i totOut : Nat)
    (outOff sources : Array Nat) : Array Nat × Array Nat × Nat :=
  if i < n then
    let sources := if inW[i]! == 0 then sources.push i else sources
    prefixSumAndSources inW outDeg n (i + 1) (totOut + outDeg[i]!) (outOff.push totOut) sources
  else (outOff.push totOut, sources, totOut)

private partial def writeSlotsOnly (segments : Array HyperEdgeSegment) (slots : Array Nat) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeSlotsOnly (segments.modify i (HyperEdgeSegment.setRoutingSlot (slots[i]! : Int))) slots (i + 1)
  else segments

private structure AppliedCyclesRest where
  endsRest : Array (Array Nat)
  inWeights : Array Nat
  outDeg : Array Nat
  deriving Inhabited

/-- Applies `applyCyclesAndCount` in place to every chunk of `endsRest` (stealing each chunk with
refcount 1 via `set! c #[]`). -/
private partial def applyCyclesAndCountRest (weightsRest : Array (Array Nat)) (mark : Array Nat) (n : USize)
    (hMark : mark.size = n.toNat) (c : Nat) (endsRest : Array (Array Nat)) (inW outDeg : Array Nat)
    (hInW : inW.size = n.toNat) (hOutD : outDeg.size = n.toNat) : AppliedCyclesRest :=
  if hC : c < endsRest.size then
    if hW : c < weightsRest.size then
      let ec := endsRest[c]
      let endsRest := endsRest.set c #[]
      let wc := weightsRest[c]
      let mU := ec.size.toUSize
      if hS : mU.toNat ≤ ec.size ∧ mU.toNat ≤ wc.size then
        let ⟨ec, inW, outDeg⟩ :=
          applyCyclesAndCount wc mark n mU 0 hS.2 hMark ec inW outDeg hS.1 hInW hOutD
        let endsRest := endsRest.set! c ec
        if hSz : inW.size = n.toNat ∧ outDeg.size = n.toNat then
          applyCyclesAndCountRest weightsRest mark n hMark (c + 1) endsRest inW outDeg hSz.1 hSz.2
        else ⟨endsRest, inW, outDeg⟩
      else ⟨endsRest.set! c ec, inW, outDeg⟩
    else ⟨endsRest, inW, outDeg⟩
  else ⟨endsRest, inW, outDeg⟩

/-- Scatters one `endsChunk` into `outTargets`, returning `(outCur, outTargets)` for chunked CSR. -/
private partial def scatterNumberingCSRChunk (endsChunk : Array Nat) (n m d totalOut : USize)
    (hEnds : m.toNat ≤ endsChunk.size) (outCur outTargets : Array Nat)
    (hOutCur : n.toNat ≤ outCur.size) (hOutTgt : outTargets.size = totalOut.toNat) :
    Array Nat × Array Nat :=
  if h : d < m then
    have hd : d.toNat < endsChunk.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let eU := (endsChunk.uget d hd).toUInt64
    let sCode := (eU >>> 31) &&& 0x7FFFFFFF
    let tCode := eU &&& 0x7FFFFFFF
    let s := (sCode - 1).toUSize
    let t := (tCode - 1).toUSize
    if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
      have hs : s.toNat < outCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
      let pU := (outCur.uget s hs).toUInt64
      let p := pU.toUSize
      let outTargets := if hp : p < totalOut then
          have hp' : p.toNat < outTargets.size := by have := USize.lt_iff_toNat_lt.mp hp; omega
          outTargets.uset p t.toNat hp'
        else outTargets
      have hOutTgt' : outTargets.size = totalOut.toNat := by dsimp only [outTargets]; split <;> simp [hOutTgt]
      let outCur := outCur.uset s (pU + 1).toNat hs
      have hOutCur' : n.toNat ≤ outCur.size := by simp [outCur, hOutCur]
      scatterNumberingCSRChunk endsChunk n m (d + 1) totalOut hEnds outCur outTargets hOutCur' hOutTgt'
    else
      scatterNumberingCSRChunk endsChunk n m (d + 1) totalOut hEnds outCur outTargets hOutCur hOutTgt
  else (outCur, outTargets)

private partial def scatterNumberingCSRRest (endsRest : Array (Array Nat)) (n totalOut : USize) (c : Nat)
    (outCur outTargets : Array Nat) : Array Nat :=
  if hC : c < endsRest.size then
    let ec := endsRest[c]
    let mU := ec.size.toUSize
    if hS : mU.toNat ≤ ec.size ∧ n.toNat ≤ outCur.size ∧ outTargets.size = totalOut.toNat then
      let (outCur, outTargets) := scatterNumberingCSRChunk ec n mU 0 totalOut hS.1 outCur outTargets hS.2.1 hS.2.2
      scatterNumberingCSRRest endsRest n totalOut (c + 1) outCur outTargets
    else outTargets
  else outTargets

/-- Fused `breakNonCriticalCycles` + `topologicalNumbering` for `routeEdges` when the graph is in
append-only flat mode, every segment has at least one incoming coordinate, and initial slots are 0;
handles both single-head and chunked tables and falls back to `breakNonCriticalCyclesInternal` +
`topologicalNumbering` otherwise. Taking `g` by ownership ensures `takeFlatHeads`/`takeFlatAll`
moves `endsHead`/`endsRest` with refcount 1 so `applyCyclesAndCount` mutates them in place. -/
private def breakCyclesAndNumberOrFallback (g : SegmentGraph) (random : Random) : SegmentGraph × Random :=
  let n := g.segments.size
  let m := g.deps.count
  if !g.linksBuilt && g.deps.endsRest.isEmpty && n < 1073741824 && m < 2097152 &&
      g.segments.all (fun s => !s.incomingConnectionCoordinates.isEmpty && s.routingSlot == 0) then
    match HyperEdgeCycleDetector.computeMarksUnlinked g random with
    | none =>
      let (g, random) := breakNonCriticalCyclesInternal g random
      (topologicalNumbering g, random)
    | some (mark, random) =>
      let nU := n.toUSize
      let mU := m.toUSize
      if mark.size == nU.toNat && mU.toNat ≤ g.deps.endsHead.size && mU.toNat ≤ g.deps.weightsHead.size then
        let (gCleared, endsHead, weightsHead) := g.takeFlatHeads
        if hSizes : mU.toNat ≤ endsHead.size ∧ mU.toNat ≤ weightsHead.size ∧ mark.size = nU.toNat then
          let inW0 := Array.replicate nU.toNat 0
          let outD0 := Array.replicate nU.toNat 0
          let ⟨endsHead, inWeights, outDeg⟩ :=
            applyCyclesAndCount weightsHead mark nU mU 0 hSizes.2.1 hSizes.2.2 endsHead inW0 outD0
              hSizes.1 (by simp [inW0]) (by simp [outD0])
          let (outOff, sources, totalOut) :=
            prefixSumAndSources inWeights outDeg n 0 0 (Array.emptyWithCapacity (n + 1)) #[]
          let totOutU := totalOut.toUSize
          if hOut : nU.toNat ≤ outOff.size ∧ totOutU.toNat = totalOut ∧ mU.toNat ≤ endsHead.size then
            let outTgt0 := Array.replicate totOutU.toNat 0
            let outTargets :=
              scatterNumberingCSRSimple endsHead nU mU 0 totOutU hOut.2.2 outOff outTgt0 hOut.1 (by simp [outTgt0])
            let (slots, _, _) :=
              numberFromSourcesCSR outOff outTargets nU (Array.replicate nU.toNat 0) inWeights sources 0 0
            ({ gCleared with segments := writeSlotsOnly gCleared.segments slots 0 }, random)
          else (gCleared, random)
        else (gCleared, random)
      else
        let (g, random) := breakNonCriticalCyclesInternal g random
        (topologicalNumbering g, random)
  else if !g.linksBuilt && !g.deps.endsRest.isEmpty && n < 1073741824 && m < 1073741824 &&
      g.deps.endsHead.size == g.deps.weightsHead.size && g.deps.endsRest.size == g.deps.weightsRest.size &&
      g.segments.all (fun s => !s.incomingConnectionCoordinates.isEmpty && s.routingSlot == 0) then
    match HyperEdgeCycleDetector.computeMarksUnlinked g random with
    | none =>
      let (g, random) := breakNonCriticalCyclesInternal g random
      (topologicalNumbering g, random)
    | some (mark, random) =>
      let nU := n.toUSize
      let mHeadU := g.deps.endsHead.size.toUSize
      if mark.size == nU.toNat && mHeadU.toNat ≤ g.deps.endsHead.size && mHeadU.toNat ≤ g.deps.weightsHead.size then
        let (gCleared, endsHead, endsRest, weightsHead, weightsRest) := g.takeFlatAll
        if hSizes : mHeadU.toNat ≤ endsHead.size ∧ mHeadU.toNat ≤ weightsHead.size ∧ mark.size = nU.toNat then
          let inW0 := Array.replicate nU.toNat 0
          let outD0 := Array.replicate nU.toNat 0
          let ⟨endsHead, inWeights, outDeg⟩ :=
            applyCyclesAndCount weightsHead mark nU mHeadU 0 hSizes.2.1 hSizes.2.2 endsHead inW0 outD0
              hSizes.1 (by simp [inW0]) (by simp [outD0])
          if hRestSz : inWeights.size = nU.toNat ∧ outDeg.size = nU.toNat then
            let ⟨endsRest, inWeights, outDeg⟩ :=
              applyCyclesAndCountRest weightsRest mark nU hSizes.2.2 0 endsRest inWeights outDeg hRestSz.1 hRestSz.2
            let (outOff, sources, totalOut) :=
              prefixSumAndSources inWeights outDeg n 0 0 (Array.emptyWithCapacity (n + 1)) #[]
            let totOutU := totalOut.toUSize
            if hOut : nU.toNat ≤ outOff.size ∧ totOutU.toNat = totalOut ∧ mHeadU.toNat ≤ endsHead.size then
              let outTgt0 := Array.replicate totOutU.toNat 0
              let (outCur, outTargets) :=
                scatterNumberingCSRChunk endsHead nU mHeadU 0 totOutU hOut.2.2 outOff outTgt0 hOut.1 (by simp [outTgt0])
              let outTargets := scatterNumberingCSRRest endsRest nU totOutU 0 outCur outTargets
              let (slots, _, _) :=
                numberFromSourcesCSR outOff outTargets nU (Array.replicate nU.toNat 0) inWeights sources 0 0
              ({ gCleared with segments := writeSlotsOnly gCleared.segments slots 0 }, random)
            else (gCleared, random)
          else (gCleared, random)
        else (gCleared, random)
      else
        let (g, random) := breakNonCriticalCyclesInternal g random
        (topologicalNumbering g, random)
  else
    let (g, random) := breakNonCriticalCyclesInternal g random
    (topologicalNumbering g, random)

/-- Rust `{:?}` of a coordinate list (approximation used by the trace output only). -/
private def showCoords (cs : FloatArray) : String :=
  "[" ++ ", ".intercalate (cs.toList.map Float.toRustDisplay) ++ "]"

/-- `trace_segments(label, edge_segments)` (`ELK_TRACE_ORTHO`; the `{:.1}` formatting of Rust is
approximated with `Float.toRustDisplay`). -/
def traceSegments (gen : OrthogonalRoutingGenerator) (label : String) (g : SegmentGraph) : LayeredM Unit := do
  if !ElkTrace.global.ortho then return
  let prefix_ := gen.debugPrefix.getD "?"
  IO.eprintln s!"[orthogonal:{prefix_}] {label} segments={g.segments.size}"
  let a ← get
  for idx in [0:g.segments.size] do
    let seg := g.segment idx
    let ports := seg.ports.toList.map fun p =>
      let pt := a.port p
      let nodeName := match pt.owner with
        | some n => a.nodeDesignation n
        | none => "?"
      let anchor := ((a.portAbsoluteAnchor p).map (·.y)).getD fl0p0
      s!"{nodeName}:{pt.side}@{Float.toRustDisplay anchor}"
    IO.eprintln (s!"  seg#{idx} slot={seg.routingSlot} start={Float.toRustDisplay seg.startPosition} " ++
      s!"end={Float.toRustDisplay seg.endPosition} incoming={showCoords seg.incomingConnectionCoordinates} " ++
      s!"outgoing={showCoords seg.outgoingConnectionCoordinates} split_by={seg.splitBy.isSome} " ++
      s!"split_partner={seg.splitPartner.isSome} ports=[{", ".intercalate ports}]")

/-- `routeEdges(monitor, layeredGraph, sourceLayerNodes, sourceLayerIndex, targetLayerNodes, startPos)`:
routes the edges between the two node sets (Rust `None` layers are empty arrays) starting at
`startPos` and returns the number of routing slots used. `scope` is the `ArenaSync` membership of the
graph (computed from `graph` when not given; the orthogonal edge router passes the snapshot taken at
the start of its `process`). `sourceLayerIndex` is only used by Java's debug output (Rust ignores it). -/
def routeEdges (gen : OrthogonalRoutingGenerator) (graph : LGraphId) (sourceLayerNodes : Array LNodeId)
    (sourceLayerIndex : Int) (targetLayerNodes : Array LNodeId) (startPos : Float) (scope : Option ArenaScope := none) :
    LayeredM Nat := do
  let _ := sourceLayerIndex
  let scope ← match scope with
    | some s => pure s
    | none => withArena (ArenaScope.ofGraph · graph)
  let g ← withArena fun a =>
    -- (the map is only used for lookups, so its capacity does not matter)
    let portMap := Std.HashMap.emptyWithCapacity (portCount a sourceLayerNodes + portCount a targetLayerNodes)
    let (g, portMap) := gen.createHyperEdgeSegments a sourceLayerNodes gen.routingStrategy.sourcePortSide {} portMap
    (gen.createHyperEdgeSegments a targetLayerNodes gen.routingStrategy.targetPortSide g portMap).1
  gen.traceSegments "initial" g
  let gen := { gen with
    criticalConflictThreshold := CRITICAL_CONFLICT_THRESHOLD_FACTOR * minimumHorizontalSegmentDistance g }
  -- every dependency is created by this loop, so the critical ones are exactly those Rust counts
  let (gInit, criticalDependencyCount) := createAllDependencies gen.criticalConflictThreshold gen.conflictThreshold g
  let mut g := gInit
  let graphRandom ← LayeredM.graphRandom? graph
  let mut random := graphRandom.getD (Random.ofInt 0)
  if criticalDependencyCount >= 2 then
    let (g', r) := gen.breakCriticalCycles g random
    g := g'
    random := r
  gen.traceSegments "after_critical" g
  if !ElkTrace.global.ortho then
    let (g', r) := breakCyclesAndNumberOrFallback g random
    g := g'
    random := r
    if graphRandom.isSome then
      LayeredM.setGraphRandom graph random
  else
    let (g', r) := breakNonCriticalCyclesInternal g random
    g := g'
    random := r
    gen.traceSegments "after_noncritical" g
    if graphRandom.isSome then
      LayeredM.setGraphRandom graph random
    g := topologicalNumbering g
  let mut rankCount : Int := -1
  let mut created : Std.HashSet KVector := {}
  for i in [0:g.segments.size] do
    let seg := g.segment i
    if (seg.startPosition - seg.endPosition).abs < TOLERANCE then continue
    rankCount := max rankCount seg.routingSlot
    created ← gen.routingStrategy.calculateBendPoints g i startPos gen.edgeSpacing scope created
  return (rankCount + 1).toNat

end OrthogonalRoutingGenerator

end Elk.Alg.Layered.P5Edges.Orthogonal
