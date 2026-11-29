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
  if depValue1 < depValue2 then g.addDependency false i1 i2 (depValue2 - depValue1).toNat
  else if depValue1 > depValue2 then g.addDependency false i2 i1 (depValue1 - depValue2).toNat
  else if depValue1 > 0 && depValue2 > 0 then
    (g.addDependency false i1 i2 0).addDependency false i2 i1 0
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
incoming and of all outgoing connection coordinates (Rust `f64::min`). -/
def minimumHorizontalSegmentDistance (g : SegmentGraph) : Float :=
  fmin (minimumDifferenceOf (collectCoordinates g true)) (minimumDifferenceOf (collectCoordinates g false))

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
`RoutingSlotAssigner`): removes the zero-weight and reverses the other dependencies closing cycles. -/
def breakNonCriticalCycles (g : SegmentGraph) (random : Random) : SegmentGraph × Random :=
  let (cycleDependencies, g, random) := HyperEdgeCycleDetector.detectCycles g false random
  let g := cycleDependencies.foldl (init := g) fun g d =>
    if g.depWeight d == 0 then g.removeDependency d else g.reverseDependency d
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
private partial def numberFromSources (g : SegmentGraph) (st : Numbering) : Numbering :=
  match st with
  | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
    if h : head < queue.size then
      let node := queue[head]
      let nodeSlot := slots[node]!
      let ⟨slots, inWeight, queue, maxRank⟩ :=
        numberTargets g (g.segment node).outgoingSegmentDependencies nodeSlot 0 slots inWeight queue maxRank
      numberFromSources g ⟨slots, inWeight, outWeight, queue, head + 1, maxRank⟩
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
private partial def pullFromTargets (g : SegmentGraph) (st : Numbering) : Numbering :=
  match st with
  | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
    if h : head < queue.size then
      let node := queue[head]
      let nodeSlot := slots[node]!
      let ⟨slots, outWeight, queue, _⟩ :=
        pullSources g (g.segment node).incomingSegmentDependencies nodeSlot 0 slots outWeight queue
      pullFromTargets g ⟨slots, inWeight, outWeight, queue, head + 1, maxRank⟩
    else ⟨slots, inWeight, outWeight, queue, head, maxRank⟩

/-- Stores the routing slots and weights of `topologicalNumbering` in the segments `i, i + 1, …`. -/
private partial def writeNumbering (segments : Array HyperEdgeSegment) (st : Numbering) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeNumbering (segments.modify i (HyperEdgeSegment.setNumberingData st.slot[i]! st.inWeight[i]! st.outWeight[i]!))
      st (i + 1)
  else segments

/-! ### Fast `topologicalNumbering` on `endsHead` + `Array Nat`

When `g.deps.endsRest.isEmpty` (fewer than `2^20 - 2` dependencies) and every segment starts with
`routingSlot ≥ 0` (always true in `routeEdges`, where slots start at `0`), slots and weights are
unboxed `Nat`s (no `Int` arithmetic/comparisons) and target/source codes are read directly from
`g.deps.endsHead` (no per-edge chunk dispatch). `maxRankPlus1` represents `maxRank + 1` (`0` = `-1`). -/

private structure NumberingNatStep where
  slot : Array Nat
  weight : Array Nat
  queue : Array Nat
  maxRankPlus1 : Nat
  deriving Inhabited

private partial def numberTargetsNat (endsHead : Array Nat) (deps : Array Nat) (nodeSlot : Nat) (k : Nat)
    (slots weight queue : Array Nat) (maxRankPlus1 : Nat) : NumberingNatStep :=
  if h : k < deps.size then
    let targetCode := (endsHead[deps[k]]!.toUInt64 &&& 0x7FFFFFFF).toNat
    if targetCode != 0 then
      let target := targetCode - 1
      let newSlot := nodeSlot + 1
      let current := slots[target]!
      let slot := if current < newSlot then newSlot else current
      let inWeight := weight[target]! - 1
      let queue := if inWeight == 0 then queue.push target else queue
      let mr := if slot + 1 > maxRankPlus1 then slot + 1 else maxRankPlus1
      numberTargetsNat endsHead deps nodeSlot (k + 1) (slots.set! target slot) (weight.set! target inWeight) queue mr
    else numberTargetsNat endsHead deps nodeSlot (k + 1) slots weight queue maxRankPlus1
  else ⟨slots, weight, queue, maxRankPlus1⟩

private partial def numberFromSourcesNat (segments : Array HyperEdgeSegment) (endsHead : Array Nat)
    (slots inWeight queue : Array Nat) (head maxRankPlus1 : Nat) : Array Nat × Array Nat × Nat :=
  if h : head < queue.size then
    let node := queue[head]
    let nodeSlot := slots[node]!
    let ⟨slots, inWeight, queue, maxRankPlus1⟩ :=
      numberTargetsNat endsHead segments[node]!.outgoingSegmentDependencies nodeSlot 0 slots inWeight queue maxRankPlus1
    numberFromSourcesNat segments endsHead slots inWeight queue (head + 1) maxRankPlus1
  else (slots, inWeight, maxRankPlus1)

private partial def pullSourcesNat (segments : Array HyperEdgeSegment) (endsHead : Array Nat) (deps : Array Nat)
    (nodeSlot : Nat) (k : Nat) (slots weight queue : Array Nat) : Option NumberingNatStep :=
  if h : k < deps.size then
    let sourceCode := ((endsHead[deps[k]]!.toUInt64 >>> 31) &&& 0x7FFFFFFF).toNat
    if sourceCode != 0 && segments[sourceCode - 1]!.incomingConnectionCoordinates.isEmpty then
      if nodeSlot == 0 then none
      else
        let source := sourceCode - 1
        let newSlot := nodeSlot - 1
        let current := slots[source]!
        let slot := if current > newSlot then newSlot else current
        let outWeight := weight[source]! - 1
        let queue := if outWeight == 0 then queue.push source else queue
        pullSourcesNat segments endsHead deps nodeSlot (k + 1) (slots.set! source slot) (weight.set! source outWeight) queue
    else pullSourcesNat segments endsHead deps nodeSlot (k + 1) slots weight queue
  else some ⟨slots, weight, queue, 0⟩

private partial def pullFromTargetsNat (segments : Array HyperEdgeSegment) (endsHead : Array Nat)
    (slots outWeight queue : Array Nat) (head : Nat) : Option (Array Nat × Array Nat) :=
  if h : head < queue.size then
    let node := queue[head]
    let nodeSlot := slots[node]!
    match pullSourcesNat segments endsHead segments[node]!.incomingSegmentDependencies nodeSlot 0 slots outWeight queue with
    | some ⟨slots, outWeight, queue, _⟩ => pullFromTargetsNat segments endsHead slots outWeight queue (head + 1)
    | none => none
  else some (slots, outWeight)

private partial def writeNumberingNat (segments : Array HyperEdgeSegment) (slots inWeight outWeight : Array Nat) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeNumberingNat (segments.modify i (HyperEdgeSegment.setNumberingData (slots[i]! : Int) (inWeight[i]! : Int)
      (outWeight[i]! : Int))) slots inWeight outWeight (i + 1)
  else segments

private def topologicalNumberingRef (g : SegmentGraph) : SegmentGraph :=
  let n := g.segments.size
  let inWeights : Array Int := g.segments.map fun seg => (seg.incomingSegmentDependencies.size : Int)
  let outWeights : Array Int := g.segments.map fun seg => (seg.outgoingSegmentDependencies.size : Int)
  -- both lists in segment order
  let sources := (Array.range n).filter fun i => inWeights[i]! == 0
  let rightwardTargets := (Array.range n).filter fun i =>
    outWeights[i]! == 0 && (g.segment i).incomingConnectionCoordinates.isEmpty
  let st := numberFromSources g
    { slot := g.segments.map (·.routingSlot), inWeight := inWeights, outWeight := outWeights, queue := sources }
  let st := match st with
    | ⟨slots, inWeight, outWeight, queue, head, maxRank⟩ =>
      if maxRank > -1 then
        let slots := rightwardTargets.foldl (init := slots) fun slots node => slots.set! node maxRank
        pullFromTargets g ⟨slots, inWeight, outWeight, rightwardTargets, 0, maxRank⟩
      else ⟨slots, inWeight, outWeight, queue, head, maxRank⟩
  { g with segments := writeNumbering g.segments st 0 }

/-- `topologicalNumbering(segments)`: routing slots by longest path from the sources; afterwards the
segments with only outgoing connections and no outgoing dependencies ("rightward targets") are moved to
the highest slot and their predecessors without incoming connections pulled after them. Slots and
in/out weights are computed in local arrays and stored in the segments at the end. -/
def topologicalNumbering (g : SegmentGraph) : SegmentGraph :=
  if g.deps.endsRest.isEmpty && g.segments.all (fun s => s.routingSlot ≥ 0) then
    let n := g.segments.size
    let endsHead := g.deps.endsHead
    let inWeights : Array Nat := g.segments.map (·.incomingSegmentDependencies.size)
    let outWeights : Array Nat := g.segments.map (·.outgoingSegmentDependencies.size)
    let slots0 : Array Nat := g.segments.map fun s => s.routingSlot.toNat
    let sources := (Array.range n).filter fun i => inWeights[i]! == 0
    let rightwardTargets := (Array.range n).filter fun i =>
      outWeights[i]! == 0 && (g.segment i).incomingConnectionCoordinates.isEmpty
    let (slots, inWeights, maxRankPlus1) := numberFromSourcesNat g.segments endsHead slots0 inWeights sources 0 0
    if maxRankPlus1 > 0 then
      let maxRank := maxRankPlus1 - 1
      let slots := rightwardTargets.foldl (init := slots) fun slots node => slots.set! node maxRank
      match pullFromTargetsNat g.segments endsHead slots outWeights rightwardTargets 0 with
      | some (slots, outWeights) => { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
      | none => topologicalNumberingRef g
    else { g with segments := writeNumberingNat g.segments slots inWeights outWeights 0 }
  else topologicalNumberingRef g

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
  let mut g := createDependenciesRows gen.criticalConflictThreshold gen.conflictThreshold g.segments.size 0 g
  let criticalDependencyCount := countCriticalFrom g 0 0
  let graphRandom ← LayeredM.graphRandom? graph
  let mut random := graphRandom.getD (Random.ofInt 0)
  if criticalDependencyCount >= 2 then
    let (g', r) := gen.breakCriticalCycles g random
    g := g'
    random := r
  gen.traceSegments "after_critical" g
  let (g', r) := breakNonCriticalCycles g random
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
