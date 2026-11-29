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
  let (outs, ins) := g.allOutgoingIncomingDeps
  if criticalOnly then
    { outgoing := outs.map fun ds => ds.filter g.depIsCritical
      incoming := ins.map fun ds => ds.filter g.depIsCritical }
  else
    { outgoing := outs, incoming := ins }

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

/-! ### Fast path on flat `endsHead`/`weightsHead` + packed 1-word CSR + biased `Array Nat`

When `g.deps.endsRest.isEmpty` (all dependencies live in the flat head arrays) and all active
weights are non-negative with `(n + 3) * maxNodeWeight < 2^31`:
* Dependencies with `weight > 0` are packed into two contiguous CSR arrays (`outCSR`, `inCSR`)
  where each entry packs `(neighbor << 31) | (weight << 1) | critical` into one unboxed `Nat`
  (`< 2^60`). The inner `updateTargetsCSR` / `updateSourcesCSR` loops stream sequentially through
  `outCSR` / `inCSR` with proven `Array.uget` / `Array.uset` and `UInt64` bit arithmetic — zero
  per-segment heap arrays, zero random loads from `endsHead`/`weightsHead`, zero `lean_nat_shiftr`
  or `lean_nat_land` calls, and zero bounds checks.
* When `g.linksBuilt = false` (append-only mode), weights and degrees are collected in a single
  linear scan over `endsHead`/`weightsHead`, CSR entries are scattered in a second linear scan in
  exact creation order, and backward dependencies are bucketed in O(n + m) exact `(source, d)` order.
* When `g.linksBuilt = true` (after critical splits), CSR entries and backward dependencies are
  collected by walking each segment's intrusive doubly-linked list in exact `swap_remove` order. -/

/-- Bias added to signed marks and weights (`2^31`): fits in 32 bits (no big-literal parsing) and
keeps all biased values in `[1, 2^32)` (unboxed tagged `Nat`s). -/
private def CYCLE_BIAS : Nat := 2147483648

/-- `CYCLE_BIAS` as `UInt64`. -/
private def CYCLE_BIAS_U64 : UInt64 := 2147483648

/-- Packs `(neighbor, weight, critBit)` into one unboxed `Nat` (`< 2^60`). -/
@[inline] private def packCSR (neighbor : USize) (wU critBit : UInt64) : Nat :=
  ((neighbor.toUInt64 <<< 31) ||| (wU <<< 1) ||| critBit).toNat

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
  deriving Inhabited

private structure FastPass1 where
  inWD : Array Nat
  critInW : Array Nat
  outWD : Array Nat
  critOutW : Array Nat
  hasCrit : Bool
  ok : Bool
  deriving Inhabited

/-- Maximum single-edge weight word accepted by the packed `(weight << 21) | deg` Pass 1
(`w < 2^20`, so `weightSum < 2^40` and `(weightSum << 21) | deg < 2^61 < 2^62`). -/
private def PASS1_MAX_WWORD : Nat := 4194304

/-- Pass 1 (append-only mode): linear scan over `endsHead`/`weightsHead` collecting packed
`(weight << 21) | posDeg` per segment (halving array updates from 4 to 2 per edge) and critical
weights only when critical edges exist. -/
private partial def scanUnlinkedPass1 (endsHead weightsHead : Array Nat) (criticalOnly : Bool)
    (n m d : USize) (hEnds : m.toNat ≤ endsHead.size) (hWeights : m.toNat ≤ weightsHead.size)
    (inWD critInW outWD critOutW : Array Nat)
    (hInWD : inWD.size = n.toNat) (hCInW : critInW.size = n.toNat)
    (hOutWD : outWD.size = n.toNat) (hCOutW : critOutW.size = n.toNat)
    (hasCrit : Bool) : FastPass1 :=
  if h : d < m then
    have hdW : d.toNat < weightsHead.size := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    let wWord := weightsHead.uget d hdW
    let wU := wWord.toUInt64
    let critBit := wU &&& 1
    if criticalOnly && critBit == 0 then
      scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
        inWD critInW outWD critOutW hInWD hCInW hOutWD hCOutW hasCrit
    else
      have hdE : d.toNat < endsHead.size := by
        have := USize.lt_iff_toNat_lt.mp h
        omega
      let eU := (endsHead.uget d hdE).toUInt64
      let sCode := (eU >>> 31) &&& 0x7FFFFFFF
      let tCode := eU &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let t := (tCode - 1).toUSize
      if hBoth : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        if wWord >= PASS1_MAX_WWORD || (wU &&& 2) != 0 then
          ⟨inWD, critInW, outWD, critOutW, hasCrit, false⟩
        else
          let w := wU >>> 2
          if w == 0 then
            scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
              inWD critInW outWD critOutW hInWD hCInW hOutWD hCOutW (hasCrit || critBit != 0)
          else
            let delta := (w <<< 21) + 1
            have hsOut : s.toNat < outWD.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
            have htIn : t.toNat < inWD.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
            let outWD := outWD.uset s ((outWD.uget s hsOut).toUInt64 + delta).toNat hsOut
            let inWD := inWD.uset t ((inWD.uget t htIn).toUInt64 + delta).toNat htIn
            have hOutWD' : outWD.size = n.toNat := by simp [outWD, hOutWD]
            have hInWD' : inWD.size = n.toNat := by simp [inWD, hInWD]
            if critBit != 0 then
              have hsC : s.toNat < critOutW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
              have htC : t.toNat < critInW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
              let critOutW := critOutW.uset s ((critOutW.uget s hsC).toUInt64 + w).toNat hsC
              let critInW := critInW.uset t ((critInW.uget t htC).toUInt64 + w).toNat htC
              have hCOutW' : critOutW.size = n.toNat := by simp [critOutW, hCOutW]
              have hCInW' : critInW.size = n.toNat := by simp [critInW, hCInW]
              scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
                inWD critInW outWD critOutW hInWD' hCInW' hOutWD' hCOutW' true
            else
              scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
                inWD critInW outWD critOutW hInWD' hCInW hOutWD' hCOutW hasCrit
      else
        let sValid := sCode != 0 && s < n
        let tValid := tCode != 0 && t < n
        if !sValid && !tValid then
          scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
            inWD critInW outWD critOutW hInWD hCInW hOutWD hCOutW hasCrit
        else if wWord >= PASS1_MAX_WWORD || (wU &&& 2) != 0 then
          ⟨inWD, critInW, outWD, critOutW, hasCrit, false⟩
        else
          let w := wU >>> 2
          let wShift := w <<< 21
          let isCrit := critBit != 0
          let outWD := if hS : sCode != 0 ∧ s < n then
              have hs : s.toNat < outWD.size := by have := USize.lt_iff_toNat_lt.mp hS.2; omega
              outWD.uset s ((outWD.uget s hs).toUInt64 + wShift).toNat hs
            else outWD
          have hOutWD' : outWD.size = n.toNat := by dsimp only [outWD]; split <;> simp [hOutWD]
          let critOutW := if hS : isCrit ∧ sCode != 0 ∧ s < n then
              have hs : s.toNat < critOutW.size := by have := USize.lt_iff_toNat_lt.mp hS.2.2; omega
              critOutW.uset s ((critOutW.uget s hs).toUInt64 + w).toNat hs
            else critOutW
          have hCOutW' : critOutW.size = n.toNat := by dsimp only [critOutW]; split <;> simp [hCOutW]
          let inWD := if hT : tCode != 0 ∧ t < n then
              have ht : t.toNat < inWD.size := by have := USize.lt_iff_toNat_lt.mp hT.2; omega
              inWD.uset t ((inWD.uget t ht).toUInt64 + wShift).toNat ht
            else inWD
          have hInWD' : inWD.size = n.toNat := by dsimp only [inWD]; split <;> simp [hInWD]
          let critInW := if hT : isCrit ∧ tCode != 0 ∧ t < n then
              have ht : t.toNat < critInW.size := by have := USize.lt_iff_toNat_lt.mp hT.2.2; omega
              critInW.uset t ((critInW.uget t ht).toUInt64 + w).toNat ht
            else critInW
          have hCInW' : critInW.size = n.toNat := by dsimp only [critInW]; split <;> simp [hCInW]
          scanUnlinkedPass1 endsHead weightsHead criticalOnly n m (d + 1) hEnds hWeights
            inWD critInW outWD critOutW hInWD' hCInW' hOutWD' hCOutW' (hasCrit || isCrit)
  else ⟨inWD, critInW, outWD, critOutW, hasCrit, true⟩

/-- Pass 2 (append-only mode): scatters positive-weight edges into packed `outCSR` and `inCSR` in
exact creation order using proven `Array.uget`/`Array.uset`. -/
private partial def scatterUnlinkedCSR (endsHead weightsHead : Array Nat) (criticalOnly : Bool)
    (n m d totalOut totalIn : USize)
    (hEnds : m.toNat ≤ endsHead.size) (hWeights : m.toNat ≤ weightsHead.size)
    (outCur inCur outCSR inCSR : Array Nat)
    (hOutCur : n.toNat ≤ outCur.size) (hInCur : n.toNat ≤ inCur.size)
    (hOutCSR : outCSR.size = totalOut.toNat) (hInCSR : inCSR.size = totalIn.toNat) :
    Array Nat × Array Nat :=
  if h : d < m then
    have hdW : d.toNat < weightsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let wU := (weightsHead.uget d hdW).toUInt64
    let critBit := wU &&& 1
    let w := wU >>> 2
    if w == 0 || (criticalOnly && critBit == 0) then
      scatterUnlinkedCSR endsHead weightsHead criticalOnly n m (d + 1) totalOut totalIn hEnds hWeights
        outCur inCur outCSR inCSR hOutCur hInCur hOutCSR hInCSR
    else
      have hdE : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let eU := (endsHead.uget d hdE).toUInt64
      let sCode := (eU >>> 31) &&& 0x7FFFFFFF
      let tCode := eU &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let t := (tCode - 1).toUSize
      if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        have hs : s.toNat < outCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
        have ht : t.toNat < inCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.2.2; omega
        let pOutU := (outCur.uget s hs).toUInt64
        let pOut := pOutU.toUSize
        let pInU := (inCur.uget t ht).toUInt64
        let pIn := pInU.toUSize
        let outCSR := if hpO : pOut < totalOut then
            have hpO' : pOut.toNat < outCSR.size := by have := USize.lt_iff_toNat_lt.mp hpO; omega
            outCSR.uset pOut (packCSR t w critBit) hpO'
          else outCSR
        have hOutCSR' : outCSR.size = totalOut.toNat := by dsimp only [outCSR]; split <;> simp [hOutCSR]
        let outCur := outCur.uset s (pOutU + 1).toNat hs
        have hOutCur' : n.toNat ≤ outCur.size := by simp [outCur, hOutCur]
        let inCSR := if hpI : pIn < totalIn then
            have hpI' : pIn.toNat < inCSR.size := by have := USize.lt_iff_toNat_lt.mp hpI; omega
            inCSR.uset pIn (packCSR s w critBit) hpI'
          else inCSR
        have hInCSR' : inCSR.size = totalIn.toNat := by dsimp only [inCSR]; split <;> simp [hInCSR]
        let inCur := inCur.uset t (pInU + 1).toNat ht
        have hInCur' : n.toNat ≤ inCur.size := by simp [inCur, hInCur]
        scatterUnlinkedCSR endsHead weightsHead criticalOnly n m (d + 1) totalOut totalIn hEnds hWeights
          outCur inCur outCSR inCSR hOutCur' hInCur' hOutCSR' hInCSR'
      else
        scatterUnlinkedCSR endsHead weightsHead criticalOnly n m (d + 1) totalOut totalIn hEnds hWeights
          outCur inCur outCSR inCSR hOutCur hInCur hOutCSR hInCSR
  else (outCSR, inCSR)

private structure LinkedSideStep where
  total : Nat
  critical : Nat
  csr : Array Nat
  ok : Bool
  deriving Inhabited

/-- Walks one segment's outgoing linked list, summing weights and appending packed CSR entries. -/
private partial def walkOutLinked (endsHead weightsHead outLinksHead : Array Nat) (criticalOnly : Bool)
    (n : USize) (code : Nat) (total crit : UInt64) (csr : Array Nat) : LinkedSideStep :=
  if code == 0 then ⟨total.toNat, crit.toNat, csr, true⟩
  else
    let d := code - 1
    let nextCode := lowerField outLinksHead[d]!
    let wWord := weightsHead[d]!
    let wU := wWord.toUInt64
    let critBit := wU &&& 1
    if criticalOnly && critBit == 0 then
      walkOutLinked endsHead weightsHead outLinksHead criticalOnly n nextCode total crit csr
    else if wWord >= CYCLE_BIAS || (wU &&& 2) != 0 then
      ⟨0, 0, csr, false⟩
    else
      let w := wU >>> 2
      let crit := if critBit != 0 then crit + w else crit
      let tCode := (endsHead[d]!.toUInt64) &&& 0x7FFFFFFF
      let t := (tCode - 1).toUSize
      let csr := if w > 0 && tCode != 0 && t < n then csr.push (packCSR t w critBit) else csr
      walkOutLinked endsHead weightsHead outLinksHead criticalOnly n nextCode (total + w) crit csr

/-- Walks one segment's incoming linked list, summing weights and appending packed CSR entries. -/
private partial def walkInLinked (endsHead weightsHead inLinksHead : Array Nat) (criticalOnly : Bool)
    (n : USize) (code : Nat) (total crit : UInt64) (csr : Array Nat) : LinkedSideStep :=
  if code == 0 then ⟨total.toNat, crit.toNat, csr, true⟩
  else
    let d := code - 1
    let nextCode := lowerField inLinksHead[d]!
    let wWord := weightsHead[d]!
    let wU := wWord.toUInt64
    let critBit := wU &&& 1
    if criticalOnly && critBit == 0 then
      walkInLinked endsHead weightsHead inLinksHead criticalOnly n nextCode total crit csr
    else if wWord >= CYCLE_BIAS || (wU &&& 2) != 0 then
      ⟨0, 0, csr, false⟩
    else
      let w := wU >>> 2
      let crit := if critBit != 0 then crit + w else crit
      let sCode := (endsHead[d]!.toUInt64 >>> 31) &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let csr := if w > 0 && sCode != 0 && s < n then csr.push (packCSR s w critBit) else csr
      walkInLinked endsHead weightsHead inLinksHead criticalOnly n nextCode (total + w) crit csr

private structure LinkedCSRBuild where
  inW : Array Nat
  critInW : Array Nat
  outW : Array Nat
  critOutW : Array Nat
  outOff : Array Nat
  inOff : Array Nat
  outCSR : Array Nat
  inCSR : Array Nat
  sources : Array Nat
  sinks : Array Nat
  maxW : Nat
  ok : Bool
  deriving Inhabited

/-- Builds packed `outCSR`/`inCSR`, biased weights, and initial queues from the doubly-linked pool
(preserving exact `swap_remove` order). -/
private partial def buildLinkedCSRLoop (endsHead weightsHead outLinksHead inLinksHead outEnds inEnds : Array Nat)
    (criticalOnly : Bool) (n : USize) (bias i : Nat)
    (inW critInW outW critOutW outOff inOff outCSR inCSR sources sinks : Array Nat) (maxW : Nat) : LinkedCSRBuild :=
  if i < n.toNat then
    let outOff := outOff.push outCSR.size
    let inOff := inOff.push inCSR.size
    let inS := walkInLinked endsHead weightsHead inLinksHead criticalOnly n (upperField inEnds[i]!) 0 0 inCSR
    if !inS.ok then
      ⟨inW, critInW, outW, critOutW, outOff, inOff, outCSR, inS.csr, sources, sinks, maxW, false⟩
    else
      let outS := walkOutLinked endsHead weightsHead outLinksHead criticalOnly n (upperField outEnds[i]!) 0 0 outCSR
      if !outS.ok then
        ⟨inW, critInW, outW, critOutW, outOff, inOff, outS.csr, inS.csr, sources, sinks, maxW, false⟩
      else
        let inV := if criticalOnly then inS.critical else inS.total
        let outV := if criticalOnly then outS.critical else outS.total
        let maxW := max maxW (max inS.total outS.total)
        let sinks := if outV == 0 then sinks.push i else sinks
        let sources := if outV != 0 && inV == 0 then sources.push i else sources
        buildLinkedCSRLoop endsHead weightsHead outLinksHead inLinksHead outEnds inEnds criticalOnly n bias (i + 1)
          (inW.push (bias + inV)) (critInW.push (bias + inS.critical))
          (outW.push (bias + outV)) (critOutW.push (bias + outS.critical))
          outOff inOff outS.csr inS.csr sources sinks maxW
  else
    ⟨inW, critInW, outW, critOutW, outOff.push outCSR.size, inOff.push inCSR.size, outCSR, inCSR, sources, sinks, maxW, true⟩

private structure BiasInit where
  inW : Array Nat
  critInW : Array Nat
  outW : Array Nat
  critOutW : Array Nat
  outOff : Array Nat
  inOff : Array Nat
  totalOut : Nat
  totalIn : Nat
  sources : Array Nat
  sinks : Array Nat
  maxW : Nat
  deriving Inhabited

/-- Unpacks `(weight << 21) | deg`, adds `bias` to the four weight arrays, collects initial
`sources`/`sinks`, computes `maxW`, and prefix-sums degrees into `outOff`/`inOff` in one O(n) pass. -/
private partial def finalizeUnlinkedInit (n bias i : Nat)
    (inWD critInW outWD critOutW outOff inOff sources sinks : Array Nat) (totOut totIn maxW : Nat) : BiasInit :=
  if i < n then
    let inPacked := inWD[i]!.toUInt64
    let outPacked := outWD[i]!.toUInt64
    let inV := (inPacked >>> 21).toNat
    let inD := (inPacked &&& 0x1FFFFF).toNat
    let outV := (outPacked >>> 21).toNat
    let outD := (outPacked &&& 0x1FFFFF).toNat
    let maxW := max maxW (max inV outV)
    let sinks := if outV == 0 then sinks.push i else sinks
    let sources := if outV != 0 && inV == 0 then sources.push i else sources
    let inWD := inWD.set! i (bias + inV)
    let critInW := critInW.set! i (bias + critInW[i]!)
    let outWD := outWD.set! i (bias + outV)
    let critOutW := critOutW.set! i (bias + critOutW[i]!)
    let outOff := outOff.push totOut
    let inOff := inOff.push totIn
    finalizeUnlinkedInit n bias (i + 1) inWD critInW outWD critOutW outOff inOff sources sinks
      (totOut + outD) (totIn + inD) maxW
  else
    ⟨inWD, critInW, outWD, critOutW, outOff.push totOut, inOff.push totIn, totOut, totIn, sources, sinks, maxW⟩

private partial def makeBytes (n : Nat) (v : UInt8) (i : Nat) (b : ByteArray) : ByteArray :=
  if i < n then makeBytes n v (i + 1) (b.push v) else b

private partial def makeInitialMarks (n bias i : Nat) (acc : Array Nat) : Array Nat :=
  if i < n then makeInitialMarks n bias (i + 1) (acc.push (bias - 1 - i)) else acc

private partial def makeReverseOrder (n : Nat) (acc : Array Nat) : Array Nat :=
  if n == 0 then acc else makeReverseOrder (n - 1) (acc.push (n - 1))

private structure FastNeighborUpdate where
  weight : Array Nat
  criticalWeight : Array Nat
  queue : Array Nat
  deriving Inhabited

/-- Inner outgoing neighbor update over packed `outCSR[k .. stop)`: sequential L1-friendly reads,
proven `Array.uget`/`Array.uset`, and unboxed `UInt64` bit/arithmetic operations. -/
private partial def updateTargetsCSR (outCSR : Array Nat) (k stop : USize) (hStop : stop.toNat ≤ outCSR.size)
    (n : USize) (biasU : UInt64) (mark outWeight : Array Nat)
    (inWeight criticalInWeight sources : Array Nat)
    (hM : mark.size = n.toNat) (hO : outWeight.size = n.toNat)
    (hI : inWeight.size = n.toNat) (hCI : criticalInWeight.size = n.toNat) : FastNeighborUpdate :=
  if h : k < stop then
    have hk : k.toNat < outCSR.size := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    let entry := (outCSR.uget k hk).toUInt64
    let target := (entry >>> 31).toUSize
    if hT : target < n then
      have htM : target.toNat < mark.size := by
        have := USize.lt_iff_toNat_lt.mp hT
        omega
      if (mark.uget target htM).toUInt64 < biasU then
        have htI : target.toNat < inWeight.size := by
          have := USize.lt_iff_toNat_lt.mp hT
          omega
        let wU := (entry >>> 1) &&& 0x3FFFFFFF
        let newInU := (inWeight.uget target htI).toUInt64 - wU
        let inWeight := inWeight.uset target newInU.toNat htI
        have hI' : inWeight.size = n.toNat := by simp [inWeight, hI]
        let criticalInWeight :=
          if entry &&& 1 != 0 then
            have htC : target.toNat < criticalInWeight.size := by
              have := USize.lt_iff_toNat_lt.mp hT
              omega
            criticalInWeight.uset target ((criticalInWeight.uget target htC).toUInt64 - wU).toNat htC
          else criticalInWeight
        have hCI' : criticalInWeight.size = n.toNat := by dsimp only [criticalInWeight]; split <;> simp [hCI]
        let sources :=
          if newInU ≤ biasU then
            have htO : target.toNat < outWeight.size := by
              have := USize.lt_iff_toNat_lt.mp hT
              omega
            if (outWeight.uget target htO).toUInt64 > biasU then sources.push target.toNat else sources
          else sources
        updateTargetsCSR outCSR (k + 1) stop hStop n biasU mark outWeight inWeight criticalInWeight sources hM hO hI' hCI'
      else
        updateTargetsCSR outCSR (k + 1) stop hStop n biasU mark outWeight inWeight criticalInWeight sources hM hO hI hCI
    else
      updateTargetsCSR outCSR (k + 1) stop hStop n biasU mark outWeight inWeight criticalInWeight sources hM hO hI hCI
  else ⟨inWeight, criticalInWeight, sources⟩

/-- Inner incoming neighbor update over packed `inCSR[k .. stop)`. -/
private partial def updateSourcesCSR (inCSR : Array Nat) (k stop : USize) (hStop : stop.toNat ≤ inCSR.size)
    (n : USize) (biasU : UInt64) (mark inWeight : Array Nat)
    (outWeight criticalOutWeight sinks : Array Nat)
    (hM : mark.size = n.toNat) (hI : inWeight.size = n.toNat)
    (hO : outWeight.size = n.toNat) (hCO : criticalOutWeight.size = n.toNat) : FastNeighborUpdate :=
  if h : k < stop then
    have hk : k.toNat < inCSR.size := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    let entry := (inCSR.uget k hk).toUInt64
    let source := (entry >>> 31).toUSize
    if hS : source < n then
      have hsM : source.toNat < mark.size := by
        have := USize.lt_iff_toNat_lt.mp hS
        omega
      if (mark.uget source hsM).toUInt64 < biasU then
        have hsO : source.toNat < outWeight.size := by
          have := USize.lt_iff_toNat_lt.mp hS
          omega
        let wU := (entry >>> 1) &&& 0x3FFFFFFF
        let newOutU := (outWeight.uget source hsO).toUInt64 - wU
        let outWeight := outWeight.uset source newOutU.toNat hsO
        have hO' : outWeight.size = n.toNat := by simp [outWeight, hO]
        let criticalOutWeight :=
          if entry &&& 1 != 0 then
            have hsC : source.toNat < criticalOutWeight.size := by
              have := USize.lt_iff_toNat_lt.mp hS
              omega
            criticalOutWeight.uset source ((criticalOutWeight.uget source hsC).toUInt64 - wU).toNat hsC
          else criticalOutWeight
        have hCO' : criticalOutWeight.size = n.toNat := by dsimp only [criticalOutWeight]; split <;> simp [hCO]
        let sinks :=
          if newOutU ≤ biasU then
            have hsI : source.toNat < inWeight.size := by
              have := USize.lt_iff_toNat_lt.mp hS
              omega
            if (inWeight.uget source hsI).toUInt64 > biasU then sinks.push source.toNat else sinks
          else sinks
        updateSourcesCSR inCSR (k + 1) stop hStop n biasU mark inWeight outWeight criticalOutWeight sinks hM hI hO' hCO'
      else
        updateSourcesCSR inCSR (k + 1) stop hStop n biasU mark inWeight outWeight criticalOutWeight sinks hM hI hO hCO
    else
      updateSourcesCSR inCSR (k + 1) stop hStop n biasU mark inWeight outWeight criticalOutWeight sinks hM hI hO hCO
  else ⟨outWeight, criticalOutWeight, sinks⟩

private def processSegmentCSR (outOff outCSR inOff inCSR : Array Nat) (n : USize) (biasU : UInt64)
    (st : FastState) (segment mark : Nat) : FastState :=
  if segment < n.toNat then
    match st with
    | ⟨marks, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩ =>
      let (unprocessed, unprocessedCount) :=
        if unprocessed.get! segment != 0 then (unprocessed.set! segment 0, unprocessedCount - 1)
        else (unprocessed, unprocessedCount)
      let marks := marks.set! segment mark
      let o0 := outOff[segment]!.toUSize
      let o1 := outOff[segment + 1]!.toUSize
      let ⟨inWeight, criticalInWeight, sources⟩ :=
        if hO : o1.toNat ≤ outCSR.size ∧ marks.size = n.toNat ∧ outWeight.size = n.toNat ∧
            inWeight.size = n.toNat ∧ criticalInWeight.size = n.toNat then
          updateTargetsCSR outCSR o0 o1 hO.1 n biasU marks outWeight inWeight criticalInWeight sources
            hO.2.1 hO.2.2.1 hO.2.2.2.1 hO.2.2.2.2
        else ⟨inWeight, criticalInWeight, sources⟩
      let i0 := inOff[segment]!.toUSize
      let i1 := inOff[segment + 1]!.toUSize
      let ⟨outWeight, criticalOutWeight, sinks⟩ :=
        if hI : i1.toNat ≤ inCSR.size ∧ marks.size = n.toNat ∧ inWeight.size = n.toNat ∧
            outWeight.size = n.toNat ∧ criticalOutWeight.size = n.toNat then
          updateSourcesCSR inCSR i0 i1 hI.1 n biasU marks inWeight outWeight criticalOutWeight sinks
            hI.2.1 hI.2.2.1 hI.2.2.2.1 hI.2.2.2.2
        else ⟨outWeight, criticalOutWeight, sinks⟩
      ⟨marks, inWeight, criticalInWeight, outWeight, criticalOutWeight, sources, sourcesHead, sinks, sinksHead,
        unprocessed, unprocessedCount, order, nextSinkMark, nextSourceMark⟩
  else st

private partial def drainSinksCSR (outOff outCSR inOff inCSR : Array Nat) (n : USize) (biasU : UInt64)
    (st : FastState) : FastState :=
  if h : st.sinksHead < st.sinks.size then
    let sink := st.sinks[st.sinksHead]
    let mark := st.nextSinkMark
    let st := { st with sinksHead := st.sinksHead + 1, nextSinkMark := mark - 1 }
    drainSinksCSR outOff outCSR inOff inCSR n biasU
      (processSegmentCSR outOff outCSR inOff inCSR n biasU st sink mark)
  else st

private partial def drainSourcesCSR (outOff outCSR inOff inCSR : Array Nat) (n : USize) (biasU : UInt64)
    (st : FastState) : FastState :=
  if h : st.sourcesHead < st.sources.size then
    let source := st.sources[st.sourcesHead]
    let mark := st.nextSourceMark
    let st := { st with sourcesHead := st.sourcesHead + 1, nextSourceMark := mark + 1 }
    drainSourcesCSR outOff outCSR inOff inCSR n biasU
      (processSegmentCSR outOff outCSR inOff inCSR n biasU st source mark)
  else st

private partial def maxOutflowSegmentsFast (order inWeight criticalInWeight outWeight criticalOutWeight : Array Nat)
    (unprocessed : ByteArray) (checkCrit : Bool) (n : USize) (biasU : UInt64)
    (k stop : USize) (hStop : stop.toNat ≤ order.size)
    (hU : unprocessed.size = n.toNat) (hI : inWeight.size = n.toNat) (hCI : criticalInWeight.size = n.toNat)
    (hO : outWeight.size = n.toNat) (hCO : criticalOutWeight.size = n.toNat)
    (maxOutflow : UInt64) (maxSegments : Array Nat) : Array Nat :=
  if h : k < stop then
    have hk : k.toNat < order.size := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    let i := (order.uget k hk).toUSize
    if hi : i < n then
      have hiU : i.toNat < unprocessed.size := by
        have := USize.lt_iff_toNat_lt.mp hi
        omega
      if unprocessed.uget i hiU != 0 then
        let critHit :=
          if checkCrit then
            have hiCO : i.toNat < criticalOutWeight.size := by have := USize.lt_iff_toNat_lt.mp hi; omega
            have hiCI : i.toNat < criticalInWeight.size := by have := USize.lt_iff_toNat_lt.mp hi; omega
            (criticalOutWeight.uget i hiCO).toUInt64 > biasU && (criticalInWeight.uget i hiCI).toUInt64 ≤ biasU
          else false
        if critHit then #[i.toNat]
        else
          have hiO : i.toNat < outWeight.size := by have := USize.lt_iff_toNat_lt.mp hi; omega
          have hiI : i.toNat < inWeight.size := by have := USize.lt_iff_toNat_lt.mp hi; omega
          let outflow := (outWeight.uget i hiO).toUInt64 + biasU - (inWeight.uget i hiI).toUInt64
          if outflow > maxOutflow then
            let ms := if maxSegments.size == 1 then maxSegments.set! 0 i.toNat else #[i.toNat]
            maxOutflowSegmentsFast order inWeight criticalInWeight outWeight criticalOutWeight unprocessed checkCrit
              n biasU (k + 1) stop hStop hU hI hCI hO hCO outflow ms
          else if outflow == maxOutflow then
            maxOutflowSegmentsFast order inWeight criticalInWeight outWeight criticalOutWeight unprocessed checkCrit
              n biasU (k + 1) stop hStop hU hI hCI hO hCO maxOutflow (maxSegments.push i.toNat)
          else
            maxOutflowSegmentsFast order inWeight criticalInWeight outWeight criticalOutWeight unprocessed checkCrit
              n biasU (k + 1) stop hStop hU hI hCI hO hCO maxOutflow maxSegments
      else
        maxOutflowSegmentsFast order inWeight criticalInWeight outWeight criticalOutWeight unprocessed checkCrit
          n biasU (k + 1) stop hStop hU hI hCI hO hCO maxOutflow maxSegments
    else
      maxOutflowSegmentsFast order inWeight criticalInWeight outWeight criticalOutWeight unprocessed checkCrit
        n biasU (k + 1) stop hStop hU hI hCI hO hCO maxOutflow maxSegments
  else maxSegments

private partial def compactOrderFast (order : Array Nat) (unprocessed : ByteArray) (k : Nat) (acc : Array Nat) : Array Nat :=
  if h : k < order.size then
    let i := order[k]
    compactOrderFast order unprocessed (k + 1) (if unprocessed.get! i != 0 then acc.push i else acc)
  else acc

private partial def linearOrderingLoopCSR (outOff outCSR inOff inCSR : Array Nat) (checkCrit : Bool)
    (n : USize) (biasU : UInt64) (st : FastState) (random : Random) : FastState × Random :=
  if st.unprocessedCount == 0 then (st, random)
  else
    let st := drainSourcesCSR outOff outCSR inOff inCSR n biasU
      (drainSinksCSR outOff outCSR inOff inCSR n biasU st)
    let st := if st.order.size > 2 * st.unprocessedCount then
        { st with order := compactOrderFast st.order st.unprocessed 0 (Array.emptyWithCapacity st.unprocessedCount) }
      else st
    let ordStop := st.order.size.toUSize
    let maxSegments :=
      if hOrd : ordStop.toNat ≤ st.order.size ∧ st.unprocessed.size = n.toNat ∧
          st.inWeight.size = n.toNat ∧ st.criticalInWeight.size = n.toNat ∧
          st.outWeight.size = n.toNat ∧ st.criticalOutWeight.size = n.toNat then
        maxOutflowSegmentsFast st.order st.inWeight st.criticalInWeight st.outWeight st.criticalOutWeight
          st.unprocessed checkCrit n biasU 0 ordStop hOrd.1 hOrd.2.1 hOrd.2.2.1 hOrd.2.2.2.1 hOrd.2.2.2.2.1
          hOrd.2.2.2.2.2 0 #[]
      else #[]
    if maxSegments.isEmpty then linearOrderingLoopCSR outOff outCSR inOff inCSR checkCrit n biasU st random
    else
      let (pick, random) := random.nextInt (maxSegments.size : Int)
      let maxNode := maxSegments[pick.toNat]!
      let mark := st.nextSourceMark
      let st := processSegmentCSR outOff outCSR inOff inCSR n biasU
        { st with nextSourceMark := mark + 1 } maxNode mark
      linearOrderingLoopCSR outOff outCSR inOff inCSR checkCrit n biasU st random

/-- Collects backward `(source, d)` pairs and per-source counts in one linear scan (append-only mode). -/
private partial def scanBackwardUnlinked (endsHead weightsHead mark : Array Nat) (criticalOnly : Bool)
    (n m d : USize) (hEnds : m.toNat ≤ endsHead.size) (hWeights : m.toNat ≤ weightsHead.size)
    (hMark : mark.size = n.toNat) (counts : Array Nat) (hCnt : counts.size = n.toNat)
    (pairs : Array Nat) : Array Nat × Array Nat :=
  if h : d < m then
    have hdW : d.toNat < weightsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    if criticalOnly && ((weightsHead.uget d hdW).toUInt64 &&& 1 == 0) then
      scanBackwardUnlinked endsHead weightsHead mark criticalOnly n m (d + 1) hEnds hWeights hMark counts hCnt pairs
    else
      have hdE : d.toNat < endsHead.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let eU := (endsHead.uget d hdE).toUInt64
      let sCode := (eU >>> 31) &&& 0x7FFFFFFF
      let tCode := eU &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let t := (tCode - 1).toUSize
      if hS : sCode != 0 ∧ s < n ∧ tCode != 0 then
        have hsM : s.toNat < mark.size := by have := USize.lt_iff_toNat_lt.mp hS.2.1; omega
        let sMark := (mark.uget s hsM).toUInt64
        let tMark := if hT : t < n then
            have htM : t.toNat < mark.size := by have := USize.lt_iff_toNat_lt.mp hT; omega
            (mark.uget t htM).toUInt64
          else 0
        if sMark > tMark then
          have hsC : s.toNat < counts.size := by have := USize.lt_iff_toNat_lt.mp hS.2.1; omega
          let counts := counts.uset s ((counts.uget s hsC).toUInt64 + 1).toNat hsC
          have hCnt' : counts.size = n.toNat := by simp [counts, hCnt]
          let pairs := pairs.push ((s.toUInt64 <<< 31) ||| d.toUInt64).toNat
          scanBackwardUnlinked endsHead weightsHead mark criticalOnly n m (d + 1) hEnds hWeights hMark counts hCnt' pairs
        else
          scanBackwardUnlinked endsHead weightsHead mark criticalOnly n m (d + 1) hEnds hWeights hMark counts hCnt pairs
      else
        scanBackwardUnlinked endsHead weightsHead mark criticalOnly n m (d + 1) hEnds hWeights hMark counts hCnt pairs
  else (counts, pairs)

private partial def prefixSumBack (counts : Array Nat) (i total : Nat) (acc : Array Nat) : Array Nat :=
  if h : i < counts.size then
    prefixSumBack counts (i + 1) (total + counts[i]) (acc.push total)
  else acc

private partial def scatterBackwardPairs (pairs : Array Nat) (k : Nat) (offsets result : Array Nat) : Array Nat :=
  if h : k < pairs.size then
    let p := pairs[k]
    let s := upperField p
    let d := lowerField p
    let pos := offsets[s]!
    scatterBackwardPairs pairs (k + 1) (offsets.set! s (pos + 1)) (result.set! pos d)
  else result

/-- Walks one segment's outgoing linked list collecting backward dependencies (`linksBuilt = true`). -/
private partial def collectBackwardOutLinked (endsHead weightsHead outLinksHead mark : Array Nat)
    (sourceMark : Nat) (criticalOnly : Bool) (code : Nat) (result : Array Nat) : Array Nat :=
  if code == 0 then result
  else
    let d := code - 1
    let nextCode := lowerField outLinksHead[d]!
    let result :=
      if !criticalOnly || ((weightsHead[d]!.toUInt64 &&& 1) != 0) then
        let tCode := (endsHead[d]!.toUInt64 &&& 0x7FFFFFFF).toNat
        if tCode != 0 && sourceMark > mark[tCode - 1]! then result.push d else result
      else result
    collectBackwardOutLinked endsHead weightsHead outLinksHead mark sourceMark criticalOnly nextCode result

private partial def collectBackwardAllLinked (endsHead weightsHead outLinksHead outEnds mark : Array Nat)
    (criticalOnly : Bool) (n i : Nat) (result : Array Nat) : Array Nat :=
  if i < n then
    let result := collectBackwardOutLinked endsHead weightsHead outLinksHead mark mark[i]! criticalOnly
      (upperField outEnds[i]!) result
    collectBackwardAllLinked endsHead weightsHead outLinksHead outEnds mark criticalOnly n (i + 1) result
  else result

private partial def shiftMarksLoop (mark : Array Nat) (markBase shiftBase i : Nat) : Array Nat :=
  if h : i < mark.size then
    let m := mark[i]
    let mark := if m < markBase then mark.set i (m + shiftBase) else mark
    shiftMarksLoop mark markBase shiftBase (i + 1)
  else mark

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
  let m := g.deps.count
  let endsHead := g.deps.endsHead
  let weightsHead := g.deps.weightsHead
  let bias := CYCLE_BIAS
  let biasU := CYCLE_BIAS_U64
  if g.deps.endsRest.isEmpty && n < bias / 4 && m < 2097152 then
    let nU := n.toUSize
    let mU := m.toUSize
    if hSizes : mU.toNat ≤ endsHead.size ∧ mU.toNat ≤ weightsHead.size ∧ nU.toNat = n then
      if !g.linksBuilt then
        let inWD0 := Array.replicate nU.toNat 0
        let cInW0 := Array.replicate nU.toNat 0
        let outWD0 := Array.replicate nU.toNat 0
        let cOutW0 := Array.replicate nU.toNat 0
        let p1 := scanUnlinkedPass1 endsHead weightsHead criticalOnly nU mU 0 hSizes.1 hSizes.2.1
          inWD0 cInW0 outWD0 cOutW0
          (by simp [inWD0]) (by simp [cInW0]) (by simp [outWD0]) (by simp [cOutW0]) false
        if p1.ok then
          let init := finalizeUnlinkedInit n bias 0
            p1.inWD p1.critInW p1.outWD p1.critOutW
            (Array.emptyWithCapacity (n + 1)) (Array.emptyWithCapacity (n + 1)) #[] #[] 0 0 0
          if init.maxW * (n + 3) < bias then
            let totOutU := init.totalOut.toUSize
            let totInU := init.totalIn.toUSize
            if hCSR : nU.toNat ≤ init.outOff.size ∧ nU.toNat ≤ init.inOff.size ∧
                totOutU.toNat = init.totalOut ∧ totInU.toNat = init.totalIn then
              let outCSR0 := Array.replicate totOutU.toNat 0
              let inCSR0 := Array.replicate totInU.toNat 0
              let (outCSR, inCSR) :=
                scatterUnlinkedCSR endsHead weightsHead criticalOnly nU mU 0 totOutU totInU hSizes.1 hSizes.2.1
                  init.outOff init.inOff outCSR0 inCSR0 hCSR.1 hCSR.2.1 (by simp [outCSR0]) (by simp [inCSR0])
              let st : FastState :=
                { mark := makeInitialMarks n bias 0 (Array.emptyWithCapacity n)
                  inWeight := init.inW, criticalInWeight := init.critInW
                  outWeight := init.outW, criticalOutWeight := init.critOutW
                  sources := init.sources, sinks := init.sinks
                  unprocessed := makeBytes n 1 0 (ByteArray.emptyWithCapacity n), unprocessedCount := n
                  order := makeReverseOrder n (Array.emptyWithCapacity n)
                  nextSinkMark := bias + n - 1, nextSourceMark := bias + n + 1 }
              let checkCrit := !criticalOnly && p1.hasCrit
              let (st, random) := linearOrderingLoopCSR init.outOff outCSR init.inOff inCSR checkCrit nU biasU st random
              let mark := shiftMarksLoop st.mark (bias + n) (n + 1) 0
              let st := { st with mark }
              let result :=
                if hM : st.mark.size = nU.toNat then
                  let cnt0 := Array.replicate nU.toNat 0
                  let (counts, pairs) := scanBackwardUnlinked endsHead weightsHead st.mark criticalOnly nU mU 0
                    hSizes.1 hSizes.2.1 hM cnt0 (by simp [cnt0]) #[]
                  if pairs.size <= 1 then pairs.map lowerField
                  else
                    let offs := prefixSumBack counts 0 0 (Array.emptyWithCapacity n)
                    scatterBackwardPairs pairs 0 offs (Array.replicate pairs.size 0)
                else #[]
              (result, { g with segments := writeBackFast g.segments st (bias : Int) 0 }, random)
            else detectCyclesRef g criticalOnly random
          else detectCyclesRef g criticalOnly random
        else detectCyclesRef g criticalOnly random
      else
        let outLinksHead := g.deps.outLinksHead
        let inLinksHead := g.deps.inLinksHead
        if g.outEnds.size == n && g.inEnds.size == n && m ≤ outLinksHead.size && m ≤ inLinksHead.size then
          let b := buildLinkedCSRLoop endsHead weightsHead outLinksHead inLinksHead g.outEnds g.inEnds
            criticalOnly nU bias 0
            (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
            (Array.emptyWithCapacity n) (Array.emptyWithCapacity n)
            (Array.emptyWithCapacity (n + 1)) (Array.emptyWithCapacity (n + 1))
            (Array.emptyWithCapacity m) (Array.emptyWithCapacity m) #[] #[] 0
          if b.ok && b.maxW * (n + 3) < bias then
            let st : FastState :=
              { mark := makeInitialMarks n bias 0 (Array.emptyWithCapacity n)
                inWeight := b.inW, criticalInWeight := b.critInW
                outWeight := b.outW, criticalOutWeight := b.critOutW
                sources := b.sources, sinks := b.sinks
                unprocessed := makeBytes n 1 0 (ByteArray.emptyWithCapacity n), unprocessedCount := n
                order := makeReverseOrder n (Array.emptyWithCapacity n)
                nextSinkMark := bias + n - 1, nextSourceMark := bias + n + 1 }
            let (st, random) := linearOrderingLoopCSR b.outOff b.outCSR b.inOff b.inCSR (!criticalOnly) nU biasU st random
            let mark := shiftMarksLoop st.mark (bias + n) (n + 1) 0
            let st := { st with mark }
            let result := collectBackwardAllLinked endsHead weightsHead outLinksHead g.outEnds st.mark
              criticalOnly n 0 #[]
            (result, { g with segments := writeBackFast g.segments st (bias : Int) 0 }, random)
          else detectCyclesRef g criticalOnly random
        else detectCyclesRef g criticalOnly random
    else detectCyclesRef g criticalOnly random
  else detectCyclesRef g criticalOnly random

private structure ChunkedPass1 where
  inW : Array Nat
  critInW : Array Nat
  outW : Array Nat
  critOutW : Array Nat
  outDeg : Array Nat
  inDeg : Array Nat
  hasCrit : Bool
  ok : Bool
  deriving Inhabited

/-- Pass 1 (chunked append-only mode): scans one `(endsChunk, weightsChunk)` pair into separate
unpacked weight and degree arrays (no 21-bit degree packing limit; handles > `COLUMN_HEAD`
dependencies such as 2,000–5,000-port nodes). -/
private partial def scanUnlinkedChunkUnpacked (endsChunk weightsChunk : Array Nat) (n m d : USize)
    (hEnds : m.toNat ≤ endsChunk.size) (hWeights : m.toNat ≤ weightsChunk.size)
    (inW critInW outW critOutW outDeg inDeg : Array Nat)
    (hInW : inW.size = n.toNat) (hCInW : critInW.size = n.toNat)
    (hOutW : outW.size = n.toNat) (hCOutW : critOutW.size = n.toNat)
    (hOutD : outDeg.size = n.toNat) (hInD : inDeg.size = n.toNat) (hasCrit : Bool) : ChunkedPass1 :=
  if h : d < m then
    have hdW : d.toNat < weightsChunk.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let wWord := weightsChunk.uget d hdW
    let wU := wWord.toUInt64
    let critBit := wU &&& 1
    if wWord >= CYCLE_BIAS || (wU &&& 2) != 0 then
      ⟨inW, critInW, outW, critOutW, outDeg, inDeg, hasCrit, false⟩
    else
      have hdE : d.toNat < endsChunk.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let eU := (endsChunk.uget d hdE).toUInt64
      let sCode := (eU >>> 31) &&& 0x7FFFFFFF
      let tCode := eU &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let t := (tCode - 1).toUSize
      let w := wU >>> 2
      if hBoth : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        if w == 0 then
          scanUnlinkedChunkUnpacked endsChunk weightsChunk n m (d + 1) hEnds hWeights
            inW critInW outW critOutW outDeg inDeg hInW hCInW hOutW hCOutW hOutD hInD (hasCrit || critBit != 0)
        else
          have hsOut : s.toNat < outW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
          have htIn : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
          have hsD : s.toNat < outDeg.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
          have htD : t.toNat < inDeg.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
          let outW := outW.uset s ((outW.uget s hsOut).toUInt64 + w).toNat hsOut
          let inW := inW.uset t ((inW.uget t htIn).toUInt64 + w).toNat htIn
          let outDeg := outDeg.uset s ((outDeg.uget s hsD).toUInt64 + 1).toNat hsD
          let inDeg := inDeg.uset t ((inDeg.uget t htD).toUInt64 + 1).toNat htD
          have hOutW' : outW.size = n.toNat := by simp [outW, hOutW]
          have hInW' : inW.size = n.toNat := by simp [inW, hInW]
          have hOutD' : outDeg.size = n.toNat := by simp [outDeg, hOutD]
          have hInD' : inDeg.size = n.toNat := by simp [inDeg, hInD]
          if critBit != 0 then
            have hsC : s.toNat < critOutW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.1; omega
            have htC : t.toNat < critInW.size := by have := USize.lt_iff_toNat_lt.mp hBoth.2.2.2; omega
            let critOutW := critOutW.uset s ((critOutW.uget s hsC).toUInt64 + w).toNat hsC
            let critInW := critInW.uset t ((critInW.uget t htC).toUInt64 + w).toNat htC
            have hCOutW' : critOutW.size = n.toNat := by simp [critOutW, hCOutW]
            have hCInW' : critInW.size = n.toNat := by simp [critInW, hCInW]
            scanUnlinkedChunkUnpacked endsChunk weightsChunk n m (d + 1) hEnds hWeights
              inW critInW outW critOutW outDeg inDeg hInW' hCInW' hOutW' hCOutW' hOutD' hInD' true
          else
            scanUnlinkedChunkUnpacked endsChunk weightsChunk n m (d + 1) hEnds hWeights
              inW critInW outW critOutW outDeg inDeg hInW' hCInW hOutW' hCOutW hOutD' hInD' hasCrit
      else
        let isCrit := critBit != 0
        let outW := if hS : sCode != 0 ∧ s < n then
            have hs : s.toNat < outW.size := by have := USize.lt_iff_toNat_lt.mp hS.2; omega
            outW.uset s ((outW.uget s hs).toUInt64 + w).toNat hs
          else outW
        have hOutW' : outW.size = n.toNat := by dsimp only [outW]; split <;> simp [hOutW]
        let critOutW := if hS : isCrit ∧ sCode != 0 ∧ s < n then
            have hs : s.toNat < critOutW.size := by have := USize.lt_iff_toNat_lt.mp hS.2.2; omega
            critOutW.uset s ((critOutW.uget s hs).toUInt64 + w).toNat hs
          else critOutW
        have hCOutW' : critOutW.size = n.toNat := by dsimp only [critOutW]; split <;> simp [hCOutW]
        let inW := if hT : tCode != 0 ∧ t < n then
            have ht : t.toNat < inW.size := by have := USize.lt_iff_toNat_lt.mp hT.2; omega
            inW.uset t ((inW.uget t ht).toUInt64 + w).toNat ht
          else inW
        have hInW' : inW.size = n.toNat := by dsimp only [inW]; split <;> simp [hInW]
        let critInW := if hT : isCrit ∧ tCode != 0 ∧ t < n then
            have ht : t.toNat < critInW.size := by have := USize.lt_iff_toNat_lt.mp hT.2.2; omega
            critInW.uset t ((critInW.uget t ht).toUInt64 + w).toNat ht
          else critInW
        have hCInW' : critInW.size = n.toNat := by dsimp only [critInW]; split <;> simp [hCInW]
        scanUnlinkedChunkUnpacked endsChunk weightsChunk n m (d + 1) hEnds hWeights
          inW critInW outW critOutW outDeg inDeg hInW' hCInW' hOutW' hCOutW' hOutD hInD (hasCrit || isCrit)
  else ⟨inW, critInW, outW, critOutW, outDeg, inDeg, hasCrit, true⟩

private partial def scanUnlinkedRestUnpacked (endsRest weightsRest : Array (Array Nat)) (n : USize) (c : Nat)
    (p : ChunkedPass1) : ChunkedPass1 :=
  if !p.ok then p
  else if hC : c < endsRest.size then
    if hW : c < weightsRest.size then
      let ec := endsRest[c]
      let wc := weightsRest[c]
      let mU := ec.size.toUSize
      if hS : mU.toNat ≤ ec.size ∧ mU.toNat ≤ wc.size ∧ ec.size = wc.size ∧
          p.inW.size = n.toNat ∧ p.critInW.size = n.toNat ∧ p.outW.size = n.toNat ∧
          p.critOutW.size = n.toNat ∧ p.outDeg.size = n.toNat ∧ p.inDeg.size = n.toNat then
        let p' := scanUnlinkedChunkUnpacked ec wc n mU 0 hS.1 hS.2.1
          p.inW p.critInW p.outW p.critOutW p.outDeg p.inDeg
          hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2.1 hS.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.1 hS.2.2.2.2.2.2.2.2 p.hasCrit
        scanUnlinkedRestUnpacked endsRest weightsRest n (c + 1) p'
      else { p with ok := false }
    else { p with ok := false }
  else p

private partial def finalizeChunkedInit (n bias i : Nat)
    (inW critInW outW critOutW outDeg inDeg outOff inOff sources sinks : Array Nat) (totOut totIn maxW : Nat) :
    BiasInit :=
  if i < n then
    let inV := inW[i]!
    let outV := outW[i]!
    let maxW := max maxW (max inV outV)
    let sinks := if outV == 0 then sinks.push i else sinks
    let sources := if outV != 0 && inV == 0 then sources.push i else sources
    finalizeChunkedInit n bias (i + 1)
      (inW.set! i (bias + inV)) (critInW.set! i (bias + critInW[i]!))
      (outW.set! i (bias + outV)) (critOutW.set! i (bias + critOutW[i]!))
      outDeg inDeg (outOff.push totOut) (inOff.push totIn) sources sinks
      (totOut + outDeg[i]!) (totIn + inDeg[i]!) maxW
  else ⟨inW, critInW, outW, critOutW, outOff.push totOut, inOff.push totIn, totOut, totIn, sources, sinks, maxW⟩

private structure CSRScatterState where
  outCur : Array Nat
  inCur : Array Nat
  outCSR : Array Nat
  inCSR : Array Nat
  deriving Inhabited

/-- Scatters one `(endsChunk, weightsChunk)` pair into packed `outCSR`/`inCSR`, returning updated
cursors so multiple chunks concatenate into one CSR in exact creation order. -/
private partial def scatterUnlinkedCSRChunk (endsChunk weightsChunk : Array Nat) (n m d totalOut totalIn : USize)
    (hEnds : m.toNat ≤ endsChunk.size) (hWeights : m.toNat ≤ weightsChunk.size)
    (outCur inCur outCSR inCSR : Array Nat)
    (hOutCur : n.toNat ≤ outCur.size) (hInCur : n.toNat ≤ inCur.size)
    (hOutCSR : outCSR.size = totalOut.toNat) (hInCSR : inCSR.size = totalIn.toNat) : CSRScatterState :=
  if h : d < m then
    have hdW : d.toNat < weightsChunk.size := by have := USize.lt_iff_toNat_lt.mp h; omega
    let wU := (weightsChunk.uget d hdW).toUInt64
    let w := wU >>> 2
    if w == 0 then
      scatterUnlinkedCSRChunk endsChunk weightsChunk n m (d + 1) totalOut totalIn hEnds hWeights
        outCur inCur outCSR inCSR hOutCur hInCur hOutCSR hInCSR
    else
      have hdE : d.toNat < endsChunk.size := by have := USize.lt_iff_toNat_lt.mp h; omega
      let eU := (endsChunk.uget d hdE).toUInt64
      let sCode := (eU >>> 31) &&& 0x7FFFFFFF
      let tCode := eU &&& 0x7FFFFFFF
      let s := (sCode - 1).toUSize
      let t := (tCode - 1).toUSize
      if hST : sCode != 0 ∧ s < n ∧ tCode != 0 ∧ t < n then
        let critBit := wU &&& 1
        have hs : s.toNat < outCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.1; omega
        have ht : t.toNat < inCur.size := by have := USize.lt_iff_toNat_lt.mp hST.2.2.2; omega
        let pOutU := (outCur.uget s hs).toUInt64
        let pOut := pOutU.toUSize
        let pInU := (inCur.uget t ht).toUInt64
        let pIn := pInU.toUSize
        let outCSR := if hpO : pOut < totalOut then
            have hpO' : pOut.toNat < outCSR.size := by have := USize.lt_iff_toNat_lt.mp hpO; omega
            outCSR.uset pOut (packCSR t w critBit) hpO'
          else outCSR
        have hOutCSR' : outCSR.size = totalOut.toNat := by dsimp only [outCSR]; split <;> simp [hOutCSR]
        let outCur := outCur.uset s (pOutU + 1).toNat hs
        have hOutCur' : n.toNat ≤ outCur.size := by simp [outCur, hOutCur]
        let inCSR := if hpI : pIn < totalIn then
            have hpI' : pIn.toNat < inCSR.size := by have := USize.lt_iff_toNat_lt.mp hpI; omega
            inCSR.uset pIn (packCSR s w critBit) hpI'
          else inCSR
        have hInCSR' : inCSR.size = totalIn.toNat := by dsimp only [inCSR]; split <;> simp [hInCSR]
        let inCur := inCur.uset t (pInU + 1).toNat ht
        have hInCur' : n.toNat ≤ inCur.size := by simp [inCur, hInCur]
        scatterUnlinkedCSRChunk endsChunk weightsChunk n m (d + 1) totalOut totalIn hEnds hWeights
          outCur inCur outCSR inCSR hOutCur' hInCur' hOutCSR' hInCSR'
      else
        scatterUnlinkedCSRChunk endsChunk weightsChunk n m (d + 1) totalOut totalIn hEnds hWeights
          outCur inCur outCSR inCSR hOutCur hInCur hOutCSR hInCSR
  else ⟨outCur, inCur, outCSR, inCSR⟩

private partial def scatterUnlinkedCSRRest (endsRest weightsRest : Array (Array Nat))
    (n totalOut totalIn : USize) (c : Nat) (st : CSRScatterState) : CSRScatterState :=
  if hC : c < endsRest.size then
    if hW : c < weightsRest.size then
      let ec := endsRest[c]
      let wc := weightsRest[c]
      let mU := ec.size.toUSize
      if hS : mU.toNat ≤ ec.size ∧ mU.toNat ≤ wc.size ∧ n.toNat ≤ st.outCur.size ∧
          n.toNat ≤ st.inCur.size ∧ st.outCSR.size = totalOut.toNat ∧ st.inCSR.size = totalIn.toNat then
        let st' := scatterUnlinkedCSRChunk ec wc n mU 0 totalOut totalIn hS.1 hS.2.1
          st.outCur st.inCur st.outCSR st.inCSR hS.2.2.1 hS.2.2.2.1 hS.2.2.2.2.1 hS.2.2.2.2.2
        scatterUnlinkedCSRRest endsRest weightsRest n totalOut totalIn (c + 1) st'
      else st
    else st
  else st

/-- Fast-path linear-ordering mark computation for an append-only (`linksBuilt = false`) flat graph
with `criticalOnly = false`, returning `some (shiftedMarks, random)` without collecting/sorting
backward pairs or writing unused marks/weights back to `g.segments`. Handles both single-head
(`endsRest.isEmpty`) and chunked (`!endsRest.isEmpty`) tables; returns `none` when the general
`detectCycles` fallback is required (linked mode, negative/huge weights, or overflow). -/
def computeMarksUnlinked (g : SegmentGraph) (random : Random) : Option (Array Nat × Random) :=
  let n := g.segments.size
  let m := g.deps.count
  let endsHead := g.deps.endsHead
  let weightsHead := g.deps.weightsHead
  let bias := CYCLE_BIAS
  let biasU := CYCLE_BIAS_U64
  if !g.linksBuilt && g.deps.endsRest.isEmpty && n < bias / 4 && m < 2097152 then
    let nU := n.toUSize
    let mU := m.toUSize
    if hSizes : mU.toNat ≤ endsHead.size ∧ mU.toNat ≤ weightsHead.size ∧ nU.toNat = n then
      let inWD0 := Array.replicate nU.toNat 0
      let cInW0 := Array.replicate nU.toNat 0
      let outWD0 := Array.replicate nU.toNat 0
      let cOutW0 := Array.replicate nU.toNat 0
      let p1 := scanUnlinkedPass1 endsHead weightsHead false nU mU 0 hSizes.1 hSizes.2.1
        inWD0 cInW0 outWD0 cOutW0
        (by simp [inWD0]) (by simp [cInW0]) (by simp [outWD0]) (by simp [cOutW0]) false
      if p1.ok then
        let init := finalizeUnlinkedInit n bias 0
          p1.inWD p1.critInW p1.outWD p1.critOutW
          (Array.emptyWithCapacity (n + 1)) (Array.emptyWithCapacity (n + 1)) #[] #[] 0 0 0
        if init.maxW * (n + 3) < bias then
          let totOutU := init.totalOut.toUSize
          let totInU := init.totalIn.toUSize
          if hCSR : nU.toNat ≤ init.outOff.size ∧ nU.toNat ≤ init.inOff.size ∧
              totOutU.toNat = init.totalOut ∧ totInU.toNat = init.totalIn then
            let outCSR0 := Array.replicate totOutU.toNat 0
            let inCSR0 := Array.replicate totInU.toNat 0
            let (outCSR, inCSR) :=
              scatterUnlinkedCSR endsHead weightsHead false nU mU 0 totOutU totInU hSizes.1 hSizes.2.1
                init.outOff init.inOff outCSR0 inCSR0 hCSR.1 hCSR.2.1 (by simp [outCSR0]) (by simp [inCSR0])
            let st : FastState :=
              { mark := makeInitialMarks n bias 0 (Array.emptyWithCapacity n)
                inWeight := init.inW, criticalInWeight := init.critInW
                outWeight := init.outW, criticalOutWeight := init.critOutW
                sources := init.sources, sinks := init.sinks
                unprocessed := makeBytes n 1 0 (ByteArray.emptyWithCapacity n), unprocessedCount := n
                order := makeReverseOrder n (Array.emptyWithCapacity n)
                nextSinkMark := bias + n - 1, nextSourceMark := bias + n + 1 }
            let (st, random) := linearOrderingLoopCSR init.outOff outCSR init.inOff inCSR p1.hasCrit nU biasU st random
            let mark := shiftMarksLoop st.mark (bias + n) (n + 1) 0
            some (mark, random)
          else none
        else none
      else none
    else none
  else if !g.linksBuilt && !g.deps.endsRest.isEmpty && n < bias / 4 && m < 1073741824 &&
      endsHead.size == weightsHead.size && g.deps.endsRest.size == g.deps.weightsRest.size then
    let nU := n.toUSize
    let mHeadU := endsHead.size.toUSize
    if hSizes : mHeadU.toNat ≤ endsHead.size ∧ mHeadU.toNat ≤ weightsHead.size ∧ nU.toNat = n then
      let z := Array.replicate nU.toNat 0
      let pHead := scanUnlinkedChunkUnpacked endsHead weightsHead nU mHeadU 0 hSizes.1 hSizes.2.1
        z z z z z z (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z]) (by simp [z]) false
      let pAll := scanUnlinkedRestUnpacked g.deps.endsRest g.deps.weightsRest nU 0 pHead
      if pAll.ok then
        let init := finalizeChunkedInit n bias 0
          pAll.inW pAll.critInW pAll.outW pAll.critOutW pAll.outDeg pAll.inDeg
          (Array.emptyWithCapacity (n + 1)) (Array.emptyWithCapacity (n + 1)) #[] #[] 0 0 0
        if init.maxW * (n + 3) < bias then
          let totOutU := init.totalOut.toUSize
          let totInU := init.totalIn.toUSize
          if hCSR : nU.toNat ≤ init.outOff.size ∧ nU.toNat ≤ init.inOff.size ∧
              totOutU.toNat = init.totalOut ∧ totInU.toNat = init.totalIn then
            let outCSR0 := Array.replicate totOutU.toNat 0
            let inCSR0 := Array.replicate totInU.toNat 0
            let sHead := scatterUnlinkedCSRChunk endsHead weightsHead nU mHeadU 0 totOutU totInU hSizes.1 hSizes.2.1
              init.outOff init.inOff outCSR0 inCSR0 hCSR.1 hCSR.2.1 (by simp [outCSR0]) (by simp [inCSR0])
            let sAll := scatterUnlinkedCSRRest g.deps.endsRest g.deps.weightsRest nU totOutU totInU 0 sHead
            let st : FastState :=
              { mark := makeInitialMarks n bias 0 (Array.emptyWithCapacity n)
                inWeight := init.inW, criticalInWeight := init.critInW
                outWeight := init.outW, criticalOutWeight := init.critOutW
                sources := init.sources, sinks := init.sinks
                unprocessed := makeBytes n 1 0 (ByteArray.emptyWithCapacity n), unprocessedCount := n
                order := makeReverseOrder n (Array.emptyWithCapacity n)
                nextSinkMark := bias + n - 1, nextSourceMark := bias + n + 1 }
            let (st, random) :=
              linearOrderingLoopCSR init.outOff sAll.outCSR init.inOff sAll.inCSR pAll.hasCrit nU biasU st random
            let mark := shiftMarksLoop st.mark (bias + n) (n + 1) 0
            some (mark, random)
          else none
        else none
      else none
    else none
  else none

end HyperEdgeCycleDetector

end Elk.Alg.Layered.P5Edges.Orthogonal
