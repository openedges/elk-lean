import Elk.Alg.Layered.Intermediate.Wrapping.ICutIndexCalculator
import Elk.Core.Util.Sort
/-!
# `org.eclipse.elk.alg.layered.intermediate.wrapping.ARDCutIndexHeuristic`

Port of the elk-rs `ARDCutIndexHeuristic` (private struct in `breaking_point_inserter.rs` and
`single_edge_graph_wrapper.rs`, identical in both). From the desired aspect ratio the number of
chunks is derived, then equidistant cut indexes are chosen.

Follows Java (agent COV): `getChunkCount` is `(int) Math.round(Math.sqrt(sumWidth / (dar *
maxHeight)))` with Java's semantics — `x / 0` is `±Infinity` (or `NaN`), `Math.round` maps `NaN` to
`0` and saturates to `long`, and the `(int)` cast keeps the low 32 bits, so a zero denominator
yields `-1` rows (`Long.MAX_VALUE` → `-1`) and no cuts; elk-rs returned `longestPath` there and
saturated the cast to `i32`.
-/
namespace Elk.Alg.Layered.Intermediate.Wrapping

open Elk.Graph Elk.Core.Util Elk.Alg.Layered.Graph LayeredM

/-- Java `(int) Math.round(x)`: `Math.round` (`floor(x + 0.5)`, `NaN` → `0`, saturating to `long`)
followed by the narrowing `long → int` cast (low 32 bits). -/
def javaRoundToInt (x : Float) : Int := Int.wrap32 x.javaRound

namespace ARDCutIndexHeuristic

/-- `getChunkCount(graphStats)`: `(int) Math.round(Math.sqrt(sumWidth / (dar * maxHeight)))`, at most
`longestPath`. -/
def getChunkCount (gs : GraphStats) : Int :=
  let rows := javaRoundToInt (Float.sqrt (gs.sumWidth / (gs.dar * gs.maxHeight)))
  min rows (gs.longestPath : Int)

/-- `getCutIndexes(graph, graphStats)`: computes each evenly spaced target `(int) Math.round(idx *
step)` with `step = longestPath / (double) rows` for `idx ∈ [1, rows)` and moves it to the nearest
legal, unused cut index according to `gs.isCutAllowedForWrapping` (preferring the lower index on a
tie), keeping the returned cuts sorted ascending (ELK 0.12.2 `#1245`). -/
def cutIndexes (gs : GraphStats) : Array Int := Id.run do
  let rows := getChunkCount gs
  let mut cuts : Array Int := #[]
  let step := gs.longestPath.toFloat / Float.ofInt rows
  let lp : Int := gs.longestPath
  for idx in [1:rows.toNat] do
    let desiredCut := javaRoundToInt (idx.toFloat * step)
    let mut lower : Int := desiredCut - 1
    while lower > 0 && (!gs.isCutAllowedForWrapping lower || cuts.contains lower) do
      lower := lower - 1
    let mut upper : Int := desiredCut
    while upper < lp && (!gs.isCutAllowedForWrapping upper || cuts.contains upper) do
      upper := upper + 1
    let cut : Int :=
      if lower == 0 then upper
      else if upper >= lp || desiredCut - lower <= upper - desiredCut then lower
      else upper
    if cut > 0 && cut < lp && gs.isCutAllowedForWrapping cut && !cuts.contains cut then
      cuts := stableSort (cuts.push cut) compare
  return cuts

/-- The `ARDCutIndexHeuristic` calculator (not guaranteed to be valid). -/
def calculator : ICutIndexCalculator where
  getCutIndexes _ gs := return cutIndexes gs
  guaranteeValid := false

end ARDCutIndexHeuristic

end Elk.Alg.Layered.Intermediate.Wrapping
