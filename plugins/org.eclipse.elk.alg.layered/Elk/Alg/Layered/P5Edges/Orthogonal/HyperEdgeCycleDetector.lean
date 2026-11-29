import Elk.Alg.Layered.P5Edges.Orthogonal.HyperEdgeSegmentDependency
import Elk.Core.Util.Random
/-!
# `org.eclipse.elk.alg.layered.p5edges.orthogonal.HyperEdgeCycleDetector`

Port of elk-rs `p5edges/orthogonal/hyper_edge_cycle_detector.rs`: finds the dependencies that close
cycles in the segment dependency graph with the Eades–Lin–Smyth linear ordering heuristic (sinks get
marks counting down from `n - 1`, sources and max-outflow segments marks counting up from `n + 1`;
ties of the max-outflow choice are broken with the given `Random`). Every dependency pointing from a
higher to a lower mark is returned.

The source/sink queues (`VecDeque`) are arrays with a head index; like Rust they may contain a
segment more than once. Segment identity (`Rc::ptr_eq`) is the arena index.

Representation: the run reads the dependency structure of the `SegmentGraph` (unchanged during the
run) and keeps the per-segment marks and weights in local arrays (`State`), which are written back
to the segments at the end (Rust stores them in the segments). Rust's `unprocessed` list (the
segments sorted by their initial marks `-1, -2, …`, i.e. in reverse index order, shrunk by the
order-preserving `remove_segment`) is the array `order` plus a membership flag per segment: removing
clears the flag, iterating skips cleared entries, so the iteration order is the list order.
-/
namespace Elk.Alg.Layered.P5Edges.Orthogonal

open Elk.Graph Elk.Core.Util

namespace HyperEdgeCycleDetector

/-- Working state of one detection run (per segment index). -/
private structure State where
  /-- `mark`. -/
  mark : Array Int
  /-- `in_weight`. -/
  inWeight : Array Int
  /-- `critical_in_weight`. -/
  criticalInWeight : Array Int
  /-- `out_weight`. -/
  outWeight : Array Int
  /-- `critical_out_weight`. -/
  criticalOutWeight : Array Int
  /-- `sources` queue (`sourcesHead` = front). -/
  sources : Array Nat := #[]
  sourcesHead : Nat := 0
  /-- `sinks` queue (`sinksHead` = front). -/
  sinks : Array Nat := #[]
  sinksHead : Nat := 0
  /-- Membership in Rust's `unprocessed` list. -/
  unprocessed : Array Bool
  /-- Number of segments in `unprocessed`. -/
  unprocessedCount : Nat
  /-- `unprocessed` in list order (may still hold removed segments). -/
  order : Array Nat
  /-- `next_sink_mark`. -/
  nextSinkMark : Int
  /-- `next_source_mark`. -/
  nextSourceMark : Int

/-- The dependency lists a run considers, per segment: the segments' outgoing and incoming lists, or
(critical-only runs) their critical entries in list order. Every function below visits the
dependencies in list order and skips the non-critical ones of a critical-only run, so iterating the
filtered lists is the same. -/
private structure Lists where
  outgoing : Array (Array Nat)
  incoming : Array (Array Nat)

/-- The lists of a run on `g`. -/
private def Lists.of (g : SegmentGraph) (criticalOnly : Bool) : Lists :=
  if criticalOnly then
    { outgoing := g.segments.map fun seg => seg.outgoingSegmentDependencies.filter g.depIsCritical
      incoming := g.segments.map fun seg => seg.incomingSegmentDependencies.filter g.depIsCritical }
  else
    { outgoing := g.segments.map (·.outgoingSegmentDependencies)
      incoming := g.segments.map (·.incomingSegmentDependencies) }

/-- Sums of the weights of all and of the critical dependencies among `deps[k:]` (one pass). -/
private partial def sumWeights (g : SegmentGraph) (deps : Array Nat) (k : Nat) (total critical : Int) : Int × Int :=
  if h : k < deps.size then
    let d := deps[k]
    let weight := g.depWeight d
    sumWeights g deps (k + 1) (total + weight) (if g.depIsCritical d then critical + weight else critical)
  else (total, critical)

/-- Per-segment weights of `initializeState`. -/
private structure Weights where
  inWeight : Array Int
  criticalInWeight : Array Int
  outWeight : Array Int
  criticalOutWeight : Array Int

/-- Appends the (critical) in/out weights of the segments `i, i + 1, …` (`in`/`out` = the critical
weights when `criticalOnly`). -/
private partial def collectWeights (g : SegmentGraph) (ls : Lists) (criticalOnly : Bool) (i : Nat) (w : Weights) :
    Weights :=
  if h : i < ls.outgoing.size then
    let (inTotal, inCritical) := sumWeights g ls.incoming[i]! 0 0 0
    let (outTotal, outCritical) := sumWeights g ls.outgoing[i] 0 0 0
    match w with
    | ⟨inWeight, criticalInWeight, outWeight, criticalOutWeight⟩ =>
      collectWeights g ls criticalOnly (i + 1)
        ⟨inWeight.push (if criticalOnly then inCritical else inTotal), criticalInWeight.push inCritical,
          outWeight.push (if criticalOnly then outCritical else outTotal), criticalOutWeight.push outCritical⟩
  else w

/-- `initialize(segments, sources, sinks, criticalOnly)`: marks `-1, -2, …`, (critical) in/out
weights, and the initial sinks (no outgoing weight) and sources (else no incoming weight), both in
segment order. -/
private def initializeState (g : SegmentGraph) (ls : Lists) (criticalOnly : Bool) : State :=
  let n := g.segments.size
  let ⟨inWeight, criticalInWeight, outWeight, criticalOutWeight⟩ := collectWeights g ls criticalOnly 0
    ⟨Array.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n⟩
  let sinks := (Array.range n).filter fun i => outWeight[i]! == 0
  let sources := (Array.range n).filter fun i => outWeight[i]! != 0 && inWeight[i]! == 0
  { mark := (Array.range n).map fun (i : Nat) => -1 - (i : Int), inWeight, criticalInWeight, outWeight, criticalOutWeight,
    sources, sinks, unprocessed := Array.replicate n true, unprocessedCount := n,
    -- Rust `unprocessed.sort_by_key(mark)` with the distinct marks `-1 - i`: reverse index order
    order := (Array.range n).reverse,
    nextSinkMark := (n : Int) - 1, nextSourceMark := (n : Int) + 1 }

/-- The weights and queue one half of `updateNeighbors` changes (built once per processed node). -/
private structure NeighborUpdate where
  weight : Array Int
  criticalWeight : Array Int
  queue : Array Nat
  deriving Inhabited

/-- Outgoing half of `updateNeighbors`: for the dependencies `deps[k:]` of the processed node, removes
the (critical) weight from unmarked targets (`inWeight`, `criticalInWeight`) and queues those that
became sources (`sources`). The changed arrays are parameters, not fields of `State`, so a step does
not rebuild the state. -/
private partial def updateTargets (g : SegmentGraph) (deps : Array Nat) (criticalOnly : Bool) (mark outWeight : Array Int)
    (k : Nat) (inWeight criticalInWeight : Array Int) (sources : Array Nat) : NeighborUpdate :=
  if h : k < deps.size then
    let d := deps[k]
    let critical := g.depIsCritical d
    let targetCode := g.depTargetCode d
    if (!criticalOnly || critical) && targetCode != 0 then
      let target := targetCode - 1
      let weight := g.depWeight d
      if mark[target]! < 0 && weight > 0 then
        let newInWeight := inWeight[target]! - weight
        let inWeight := inWeight.set! target newInWeight
        let criticalInWeight := if critical then criticalInWeight.set! target (criticalInWeight[target]! - weight)
          else criticalInWeight
        let sources := if newInWeight <= 0 && outWeight[target]! > 0 then sources.push target else sources
        updateTargets g deps criticalOnly mark outWeight (k + 1) inWeight criticalInWeight sources
      else updateTargets g deps criticalOnly mark outWeight (k + 1) inWeight criticalInWeight sources
    else updateTargets g deps criticalOnly mark outWeight (k + 1) inWeight criticalInWeight sources
  else ⟨inWeight, criticalInWeight, sources⟩

/-- Incoming half of `updateNeighbors`: removes the (critical) weight from unmarked sources of
`deps[k:]` (`outWeight`, `criticalOutWeight`) and queues those that became sinks (`sinks`). -/
private partial def updateSources (g : SegmentGraph) (deps : Array Nat) (criticalOnly : Bool) (mark inWeight : Array Int)
    (k : Nat) (outWeight criticalOutWeight : Array Int) (sinks : Array Nat) : NeighborUpdate :=
  if h : k < deps.size then
    let d := deps[k]
    let critical := g.depIsCritical d
    let sourceCode := g.depSourceCode d
    if (!criticalOnly || critical) && sourceCode != 0 then
      let source := sourceCode - 1
      let weight := g.depWeight d
      if mark[source]! < 0 && weight > 0 then
        let newOutWeight := outWeight[source]! - weight
        let outWeight := outWeight.set! source newOutWeight
        let criticalOutWeight := if critical then criticalOutWeight.set! source (criticalOutWeight[source]! - weight)
          else criticalOutWeight
        let sinks := if newOutWeight <= 0 && inWeight[source]! > 0 then sinks.push source else sinks
        updateSources g deps criticalOnly mark inWeight (k + 1) outWeight criticalOutWeight sinks
      else updateSources g deps criticalOnly mark inWeight (k + 1) outWeight criticalOutWeight sinks
    else updateSources g deps criticalOnly mark inWeight (k + 1) outWeight criticalOutWeight sinks
  else ⟨outWeight, criticalOutWeight, sinks⟩

/-- `updateNeighbors(node, sources, sinks, criticalOnly)`: removes the node's (critical) dependency
weights from its unmarked neighbours and queues neighbours that became sources or sinks (targets
first; the sources' half sees the updated in-weights). -/
private def updateNeighbors (g : SegmentGraph) (ls : Lists) (st : State) (node : Nat) (criticalOnly : Bool) : State :=
  if h : node < ls.outgoing.size then
    match st with
    | ⟨mark, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩ =>
      let ⟨inWeight, criticalInWeight, sources⟩ :=
        updateTargets g ls.outgoing[node] criticalOnly mark outWeight 0 inWeight criticalInWeight sources
      let ⟨outWeight, criticalOutWeight, sinks⟩ :=
        updateSources g ls.incoming[node]! criticalOnly mark inWeight 0 outWeight criticalOutWeight sinks
      ⟨mark, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩
  else st

/-- Rust `remove_segment(unprocessed, segment)` followed by `segment.mark = mark` and
`updateNeighbors(segment)`. -/
private def processSegment (g : SegmentGraph) (ls : Lists) (st : State) (segment : Nat) (mark : Int) (criticalOnly : Bool) :
    State :=
  let st := if st.unprocessed[segment]! then
      { st with unprocessed := st.unprocessed.set! segment false, unprocessedCount := st.unprocessedCount - 1 }
    else st
  let st := { st with mark := st.mark.set! segment mark }
  updateNeighbors g ls st segment criticalOnly

/-- `while let Some(sink) = sinks.pop_front()`: processes the queued sinks (marks counting down). -/
private partial def drainSinks (g : SegmentGraph) (ls : Lists) (criticalOnly : Bool) (st : State) : State :=
  if h : st.sinksHead < st.sinks.size then
    let sink := st.sinks[st.sinksHead]
    let mark := st.nextSinkMark
    let st := { st with sinksHead := st.sinksHead + 1, nextSinkMark := mark - 1 }
    drainSinks g ls criticalOnly (processSegment g ls st sink mark criticalOnly)
  else st

/-- `while let Some(source) = sources.pop_front()`: processes the queued sources (marks counting up). -/
private partial def drainSources (g : SegmentGraph) (ls : Lists) (criticalOnly : Bool) (st : State) : State :=
  if h : st.sourcesHead < st.sources.size then
    let source := st.sources[st.sourcesHead]
    let mark := st.nextSourceMark
    let st := { st with sourcesHead := st.sourcesHead + 1, nextSourceMark := mark + 1 }
    drainSources g ls criticalOnly (processSegment g ls st source mark criticalOnly)
  else st

/-- The max-outflow scan over `unprocessed` (entries `order[k:]`): the first segment with critical
outgoing but no critical incoming weight (when not `criticalOnly`), else every segment with the
maximal `out_weight - in_weight`, in list order. -/
private partial def maxOutflowSegments (st : State) (criticalOnly : Bool) (k : Nat) (maxOutflow : Int)
    (maxSegments : Array Nat) : Array Nat :=
  if h : k < st.order.size then
    let i := st.order[k]
    if st.unprocessed[i]! then
      if !criticalOnly && st.criticalOutWeight[i]! > 0 && st.criticalInWeight[i]! <= 0 then #[i]
      else
        let outflow := st.outWeight[i]! - st.inWeight[i]!
        if outflow > maxOutflow then maxOutflowSegments st criticalOnly (k + 1) outflow #[i]
        else if outflow == maxOutflow then maxOutflowSegments st criticalOnly (k + 1) maxOutflow (maxSegments.push i)
        else maxOutflowSegments st criticalOnly (k + 1) maxOutflow maxSegments
    else maxOutflowSegments st criticalOnly (k + 1) maxOutflow maxSegments
  else maxSegments

/-- Rust `i32::MIN`, the initial maximal outflow. -/
private def I32_MIN : Int := -2147483648

/-- Drops the removed entries of `order` (keeping the list order). -/
private def compactOrder (order : Array Nat) (unprocessed : Array Bool) : Array Nat :=
  order.filter fun i => unprocessed[i]!

/-- The main loop of `computeLinearOrderingMarks` (`while !unprocessed.is_empty()`). -/
private partial def linearOrderingLoop (g : SegmentGraph) (ls : Lists) (criticalOnly : Bool) (st : State)
    (random : Random) : State × Random :=
  if st.unprocessedCount == 0 then (st, random)
  else
    let st := drainSources g ls criticalOnly (drainSinks g ls criticalOnly st)
    -- drop the removed entries once they make up more than half of the scanned list
    let st := if st.order.size > 2 * st.unprocessedCount then
        { st with order := compactOrder st.order st.unprocessed }
      else st
    let maxSegments := maxOutflowSegments st criticalOnly 0 I32_MIN #[]
    if maxSegments.isEmpty then linearOrderingLoop g ls criticalOnly st random
    else
      let (pick, random) := random.nextInt (maxSegments.size : Int)
      let maxNode := maxSegments[pick.toNat]!
      let mark := st.nextSourceMark
      let st := processSegment g ls { st with nextSourceMark := mark + 1 } maxNode mark criticalOnly
      linearOrderingLoop g ls criticalOnly st random

/-- `computeLinearOrderingMarks(segments, sources, sinks, criticalOnly, random)`: the marks start at
`n - 1` (sinks, counting down) and `n + 1` (sources, counting up, see `initializeState`); finally the
marks below `n` are shifted by `n + 1`. -/
private def computeLinearOrderingMarks (g : SegmentGraph) (ls : Lists) (st : State) (criticalOnly : Bool)
    (random : Random) : State × Random :=
  let n := g.segments.size
  let markBase : Int := n
  let (st, random) := linearOrderingLoop g ls criticalOnly st random
  let shiftBase : Int := (n : Int) + 1
  let mark := st.mark.map fun m => if m < markBase then m + shiftBase else m
  ({ st with mark := mark }, random)

/-- The dependencies `deps[k:]` of `source` that point to a lower mark (critical ones only when
`criticalOnly`), appended to `result`. -/
private partial def collectBackward (g : SegmentGraph) (mark : Array Int) (sourceMark : Int) (deps : Array Nat)
    (criticalOnly : Bool) (k : Nat) (result : Array Nat) : Array Nat :=
  if h : k < deps.size then
    let d := deps[k]
    let targetCode := g.depTargetCode d
    if (!criticalOnly || g.depIsCritical d) && targetCode != 0 && sourceMark > mark[targetCode - 1]! then
      collectBackward g mark sourceMark deps criticalOnly (k + 1) (result.push d)
    else collectBackward g mark sourceMark deps criticalOnly (k + 1) result
  else result

/-- Writes the marks and weights of the run to the segments `i, i + 1, …`. -/
private partial def writeBack (segments : Array HyperEdgeSegment) (st : State) (i : Nat) : Array HyperEdgeSegment :=
  if i < segments.size then
    writeBack (segments.modify i (HyperEdgeSegment.setCycleData st.mark[i]! st.inWeight[i]! st.criticalInWeight[i]!
      st.outWeight[i]! st.criticalOutWeight[i]!)) st (i + 1)
  else segments

/-- Reference `Int` implementation of `detectCycles` (also used as fallback for chunked tables,
negative weights or very large weight sums). -/
def detectCyclesRef (g : SegmentGraph) (criticalOnly : Bool) (random : Random) : Array Nat × SegmentGraph × Random :=
  let ls := Lists.of g criticalOnly
  let st := initializeState g ls criticalOnly
  let (st, random) := computeLinearOrderingMarks g ls st criticalOnly random
  let result := ls.outgoing.size.fold (init := #[]) fun i h result =>
    collectBackward g st.mark st.mark[i]! ls.outgoing[i] criticalOnly 0 result
  (result, { g with segments := writeBack g.segments st 0 }, random)

/-! ### Fast path on `endsHead`/`weightsHead` + biased `Array Nat` + `ByteArray`

When `g.deps.endsRest.isEmpty` (all dependencies live in the flat head arrays) and all weights are
non-negative with `(n + 3) * maxNodeWeight < I32_BOUND` (`2^31`), marks and weights are kept as
biased unboxed `Nat`s (`value + bias`, `bias = 2^31`, `< 2^62`), `unprocessed` as a `ByteArray`, and
each dependency's ends and weight words are read once directly from `endsHead`/`weightsHead` (no
`Int` dispatch, no `lean_obj_once(0)`, no `COLUMN_HEAD` branch, no `Bool` boxing). -/

/-- Bias added to signed marks and weights (`2^31`): fits in 32 bits (no big-literal parsing) and
keeps all biased values in `[1, 2^32)` (unboxed tagged `Nat`s). -/
private def CYCLE_BIAS : Nat := 2147483648

private structure FastState where
  mark : Array Nat
  inWeight : Array Nat
  criticalInWeight : Array Nat
  outWeight : Array Nat
  criticalOutWeight : Array Nat
  sources : Array Nat := #[]
  sourcesHead : Nat := 0
  sinks : Array Nat := #[]
  sinksHead : Nat := 0
  unprocessed : ByteArray
  unprocessedCount : Nat
  order : Array Nat
  nextSinkMark : Nat
  nextSourceMark : Nat

private structure FastSum where
  total : Nat
  critical : Nat
  ok : Bool
  deriving Inhabited

/-- Sums total and critical weights of `deps[k:]` directly from `weightsHead`; `ok = false` if any
weight is negative. -/
private partial def sumWeightsFast (weightsHead : Array Nat) (deps : Array Nat) (k total critical : Nat) : FastSum :=
  if h : k < deps.size then
    let wWord := weightsHead[deps[k]]!
    let zigzag := wWord >>> 1
    if zigzag &&& 1 != 0 then ⟨0, 0, false⟩
    else
      let w := zigzag >>> 1
      let crit := if wWord &&& 1 != 0 then critical + w else critical
      sumWeightsFast weightsHead deps (k + 1) (total + w) crit
  else ⟨total, critical, true⟩

private structure FastWeights where
  inWeight : Array Nat
  criticalInWeight : Array Nat
  outWeight : Array Nat
  criticalOutWeight : Array Nat
  maxWeight : Nat
  ok : Bool
  deriving Inhabited

private partial def collectWeightsFast (weightsHead : Array Nat) (ls : Lists) (criticalOnly : Bool)
    (bias i : Nat) (w : FastWeights) : FastWeights :=
  if h : i < ls.outgoing.size then
    let inS := sumWeightsFast weightsHead ls.incoming[i]! 0 0 0
    if !inS.ok then { w with ok := false }
    else
      let outS := sumWeightsFast weightsHead ls.outgoing[i] 0 0 0
      if !outS.ok then { w with ok := false }
      else
        let inV := if criticalOnly then inS.critical else inS.total
        let outV := if criticalOnly then outS.critical else outS.total
        match w with
        | ⟨inWeight, criticalInWeight, outWeight, criticalOutWeight, maxW, _⟩ =>
          let maxW := max (max maxW inS.total) outS.total
          collectWeightsFast weightsHead ls criticalOnly bias (i + 1)
            ⟨inWeight.push (bias + inV), criticalInWeight.push (bias + inS.critical),
              outWeight.push (bias + outV), criticalOutWeight.push (bias + outS.critical), maxW, true⟩
  else w

private partial def makeBytes (n : Nat) (v : UInt8) (i : Nat) (b : ByteArray) : ByteArray :=
  if i < n then makeBytes n v (i + 1) (b.push v) else b

private partial def makeInitialMarks (n bias i : Nat) (acc : Array Nat) : Array Nat :=
  if i < n then makeInitialMarks n bias (i + 1) (acc.push (bias - 1 - i)) else acc

private partial def makeReverseOrder (n : Nat) (acc : Array Nat) : Array Nat :=
  if n == 0 then acc else makeReverseOrder (n - 1) (acc.push (n - 1))

private partial def collectInitialQueues (n bias i : Nat) (inW outW : Array Nat)
    (sources sinks : Array Nat) : Array Nat × Array Nat :=
  if i < n then
    if outW[i]! == bias then collectInitialQueues n bias (i + 1) inW outW sources (sinks.push i)
    else if inW[i]! == bias then collectInitialQueues n bias (i + 1) inW outW (sources.push i) sinks
    else collectInitialQueues n bias (i + 1) inW outW sources sinks
  else (sources, sinks)

private structure FastNeighborUpdate where
  weight : Array Nat
  criticalWeight : Array Nat
  queue : Array Nat
  deriving Inhabited

private partial def updateTargetsFast (endsHead weightsHead deps : Array Nat) (criticalOnly : Bool)
    (bias : Nat) (mark outWeight : Array Nat) (k : Nat) (inWeight criticalInWeight sources : Array Nat) :
    FastNeighborUpdate :=
  if h : k < deps.size then
    let d := deps[k]
    let wWord := weightsHead[d]!
    let critical := wWord &&& 1 != 0
    if !criticalOnly || critical then
      let targetCode := (endsHead[d]!.toUInt64 &&& 0x7FFFFFFF).toNat
      if targetCode != 0 then
        let target := targetCode - 1
        let weight := wWord >>> 2
        if mark[target]! < bias && weight > 0 then
          let newInWeight := inWeight[target]! - weight
          let inWeight := inWeight.set! target newInWeight
          let criticalInWeight := if critical then criticalInWeight.set! target (criticalInWeight[target]! - weight)
            else criticalInWeight
          let sources := if newInWeight ≤ bias && outWeight[target]! > bias then sources.push target else sources
          updateTargetsFast endsHead weightsHead deps criticalOnly bias mark outWeight (k + 1) inWeight criticalInWeight sources
        else updateTargetsFast endsHead weightsHead deps criticalOnly bias mark outWeight (k + 1) inWeight criticalInWeight sources
      else updateTargetsFast endsHead weightsHead deps criticalOnly bias mark outWeight (k + 1) inWeight criticalInWeight sources
    else updateTargetsFast endsHead weightsHead deps criticalOnly bias mark outWeight (k + 1) inWeight criticalInWeight sources
  else ⟨inWeight, criticalInWeight, sources⟩

private partial def updateSourcesFast (endsHead weightsHead deps : Array Nat) (criticalOnly : Bool)
    (bias : Nat) (mark inWeight : Array Nat) (k : Nat) (outWeight criticalOutWeight sinks : Array Nat) :
    FastNeighborUpdate :=
  if h : k < deps.size then
    let d := deps[k]
    let wWord := weightsHead[d]!
    let critical := wWord &&& 1 != 0
    if !criticalOnly || critical then
      let sourceCode := ((endsHead[d]!.toUInt64 >>> 31) &&& 0x7FFFFFFF).toNat
      if sourceCode != 0 then
        let source := sourceCode - 1
        let weight := wWord >>> 2
        if mark[source]! < bias && weight > 0 then
          let newOutWeight := outWeight[source]! - weight
          let outWeight := outWeight.set! source newOutWeight
          let criticalOutWeight := if critical then criticalOutWeight.set! source (criticalOutWeight[source]! - weight)
            else criticalOutWeight
          let sinks := if newOutWeight ≤ bias && inWeight[source]! > bias then sinks.push source else sinks
          updateSourcesFast endsHead weightsHead deps criticalOnly bias mark inWeight (k + 1) outWeight criticalOutWeight sinks
        else updateSourcesFast endsHead weightsHead deps criticalOnly bias mark inWeight (k + 1) outWeight criticalOutWeight sinks
      else updateSourcesFast endsHead weightsHead deps criticalOnly bias mark inWeight (k + 1) outWeight criticalOutWeight sinks
    else updateSourcesFast endsHead weightsHead deps criticalOnly bias mark inWeight (k + 1) outWeight criticalOutWeight sinks
  else ⟨outWeight, criticalOutWeight, sinks⟩

private def processSegmentFast (endsHead weightsHead : Array Nat) (ls : Lists) (st : FastState)
    (segment mark : Nat) (criticalOnly : Bool) (bias : Nat) : FastState :=
  if h : segment < ls.outgoing.size then
    match st with
    | ⟨marks, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩ =>
      let (unprocessed, unprocessedCount) :=
        if unprocessed.get! segment != 0 then (unprocessed.set! segment 0, unprocessedCount - 1)
        else (unprocessed, unprocessedCount)
      let marks := marks.set! segment mark
      let ⟨inWeight, criticalInWeight, sources⟩ :=
        updateTargetsFast endsHead weightsHead ls.outgoing[segment] criticalOnly bias marks outWeight 0 inWeight criticalInWeight sources
      let ⟨outWeight, criticalOutWeight, sinks⟩ :=
        updateSourcesFast endsHead weightsHead ls.incoming[segment]! criticalOnly bias marks inWeight 0 outWeight criticalOutWeight sinks
      ⟨marks, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩
  else st

private partial def drainSinksFast (endsHead weightsHead : Array Nat) (ls : Lists) (criticalOnly : Bool)
    (bias : Nat) (st : FastState) : FastState :=
  if h : st.sinksHead < st.sinks.size then
    let sink := st.sinks[st.sinksHead]
    let mark := st.nextSinkMark
    let st := { st with sinksHead := st.sinksHead + 1, nextSinkMark := mark - 1 }
    drainSinksFast endsHead weightsHead ls criticalOnly bias (processSegmentFast endsHead weightsHead ls st sink mark criticalOnly bias)
  else st

private partial def drainSourcesFast (endsHead weightsHead : Array Nat) (ls : Lists) (criticalOnly : Bool)
    (bias : Nat) (st : FastState) : FastState :=
  if h : st.sourcesHead < st.sources.size then
    let source := st.sources[st.sourcesHead]
    let mark := st.nextSourceMark
    let st := { st with sourcesHead := st.sourcesHead + 1, nextSourceMark := mark + 1 }
    drainSourcesFast endsHead weightsHead ls criticalOnly bias (processSegmentFast endsHead weightsHead ls st source mark criticalOnly bias)
  else st

private partial def maxOutflowSegmentsFast (st : FastState) (criticalOnly : Bool) (bias k maxOutflow : Nat)
    (maxSegments : Array Nat) : Array Nat :=
  if h : k < st.order.size then
    let i := st.order[k]
    if st.unprocessed.get! i != 0 then
      if !criticalOnly && st.criticalOutWeight[i]! > bias && st.criticalInWeight[i]! ≤ bias then #[i]
      else
        let outflow := st.outWeight[i]! + bias - st.inWeight[i]!
        if outflow > maxOutflow then maxOutflowSegmentsFast st criticalOnly bias (k + 1) outflow #[i]
        else if outflow == maxOutflow then maxOutflowSegmentsFast st criticalOnly bias (k + 1) maxOutflow (maxSegments.push i)
        else maxOutflowSegmentsFast st criticalOnly bias (k + 1) maxOutflow maxSegments
    else maxOutflowSegmentsFast st criticalOnly bias (k + 1) maxOutflow maxSegments
  else maxSegments

private partial def compactOrderFast (order : Array Nat) (unprocessed : ByteArray) (k : Nat) (acc : Array Nat) : Array Nat :=
  if h : k < order.size then
    let i := order[k]
    compactOrderFast order unprocessed (k + 1) (if unprocessed.get! i != 0 then acc.push i else acc)
  else acc

private partial def linearOrderingLoopFast (endsHead weightsHead : Array Nat) (ls : Lists) (criticalOnly : Bool)
    (bias : Nat) (st : FastState) (random : Random) : FastState × Random :=
  if st.unprocessedCount == 0 then (st, random)
  else
    let st := drainSourcesFast endsHead weightsHead ls criticalOnly bias
      (drainSinksFast endsHead weightsHead ls criticalOnly bias st)
    let st := if st.order.size > 2 * st.unprocessedCount then
        { st with order := compactOrderFast st.order st.unprocessed 0 (Array.emptyWithCapacity st.unprocessedCount) }
      else st
    let maxSegments := maxOutflowSegmentsFast st criticalOnly bias 0 0 #[]
    if maxSegments.isEmpty then linearOrderingLoopFast endsHead weightsHead ls criticalOnly bias st random
    else
      let (pick, random) := random.nextInt (maxSegments.size : Int)
      let maxNode := maxSegments[pick.toNat]!
      let mark := st.nextSourceMark
      let st := processSegmentFast endsHead weightsHead ls { st with nextSourceMark := mark + 1 } maxNode mark criticalOnly bias
      linearOrderingLoopFast endsHead weightsHead ls criticalOnly bias st random

private partial def collectBackwardFast (endsHead weightsHead : Array Nat) (mark : Array Nat) (sourceMark : Nat)
    (deps : Array Nat) (criticalOnly : Bool) (k : Nat) (result : Array Nat) : Array Nat :=
  if h : k < deps.size then
    let d := deps[k]
    if !criticalOnly || (weightsHead[d]! &&& 1 != 0) then
      let targetCode := (endsHead[d]!.toUInt64 &&& 0x7FFFFFFF).toNat
      if targetCode != 0 && sourceMark > mark[targetCode - 1]! then
        collectBackwardFast endsHead weightsHead mark sourceMark deps criticalOnly (k + 1) (result.push d)
      else collectBackwardFast endsHead weightsHead mark sourceMark deps criticalOnly (k + 1) result
    else collectBackwardFast endsHead weightsHead mark sourceMark deps criticalOnly (k + 1) result
  else result

private partial def writeBackFast (segments : Array HyperEdgeSegment) (st : FastState) (biasInt : Int) (i : Nat) :
    Array HyperEdgeSegment :=
  if i < segments.size then
    writeBackFast (segments.modify i (HyperEdgeSegment.setCycleData
      ((st.mark[i]! : Int) - biasInt) ((st.inWeight[i]! : Int) - biasInt) ((st.criticalInWeight[i]! : Int) - biasInt)
      ((st.outWeight[i]! : Int) - biasInt) ((st.criticalOutWeight[i]! : Int) - biasInt))) st biasInt (i + 1)
  else segments

/-- `detectCycles(segments, criticalOnly, random)`: the dependencies (indices, in segment order and
then outgoing-list order) that point from a higher to a lower linear-ordering mark. Returns them with
the updated arena (marks, weights) and the advanced generator. -/
def detectCycles (g : SegmentGraph) (criticalOnly : Bool) (random : Random) : Array Nat × SegmentGraph × Random :=
  let n := g.segments.size
  let bias := CYCLE_BIAS
  if g.deps.endsRest.isEmpty && n < bias / 4 then
    let ls := Lists.of g criticalOnly
    let endsHead := g.deps.endsHead
    let weightsHead := g.deps.weightsHead
    let w := collectWeightsFast weightsHead ls criticalOnly bias 0
      ⟨Array.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n, Array.emptyWithCapacity n, 0, true⟩
    if w.ok && w.maxWeight * (n + 3) < bias then
      let (sources, sinks) := collectInitialQueues n bias 0 w.inWeight w.outWeight #[] #[]
      let st : FastState :=
        { mark := makeInitialMarks n bias 0 (Array.emptyWithCapacity n)
          inWeight := w.inWeight, criticalInWeight := w.criticalInWeight
          outWeight := w.outWeight, criticalOutWeight := w.criticalOutWeight
          sources, sinks, unprocessed := makeBytes n 1 0 (ByteArray.emptyWithCapacity n), unprocessedCount := n
          order := makeReverseOrder n (Array.emptyWithCapacity n)
          nextSinkMark := bias + n - 1, nextSourceMark := bias + n + 1 }
      let (st, random) := linearOrderingLoopFast endsHead weightsHead ls criticalOnly bias st random
      let markBase := bias + n
      let shiftBase := n + 1
      let mark := st.mark.map fun m => if m < markBase then m + shiftBase else m
      let st := { st with mark }
      let result := ls.outgoing.size.fold (init := #[]) fun i h result =>
        collectBackwardFast endsHead weightsHead st.mark st.mark[i]! ls.outgoing[i] criticalOnly 0 result
      (result, { g with segments := writeBackFast g.segments st (bias : Int) 0 }, random)
    else detectCyclesRef g criticalOnly random
  else detectCyclesRef g criticalOnly random

end HyperEdgeCycleDetector

end Elk.Alg.Layered.P5Edges.Orthogonal
