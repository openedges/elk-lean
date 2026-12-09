import Elk.Alg.Layered.Intermediate.Loops.Routing.OrthogonalSelfLoopRouter
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.intermediate.loops.routing.PolylineSelfLoopRouter`

Port of elk-rs `intermediate/loops/routing/polyline_self_loop_router.rs` (`cut_corners`) and of the
`EdgeRouting::Polyline` arm of `modify_bend_points` in `intermediate/self_loop_router.rs`: the
orthogonal route (with the port anchors added at both ends) has every corner replaced by two
points `distance` (10, `POLYLINE_SELF_LOOP_CORNER_DISTANCE`) before and after it, at most half the
adjacent segment length. Like Rust (and Java), duplicate points are kept.

ELK Java followed where elk-rs differs: Java checks "more than two points" and "orthogonal corners"
with `assert`, which the ELK Java runtime does not enable, so a chain that fails them is cut like any
other (two points give no points; a port dummy with a non-finite coordinate gives `NaN` corners).
elk-rs `assert!`s them and elk-lean threw them as `IllegalStateException` until the random `x` cases
of 2026-12-09. `Math.min` and `Math.signum` keep `NaN` and signed zeros (`javaMin`, `Float.signum`).
-/

namespace Elk.Alg.Layered.Intermediate.Loops.Routing

open Elk.Core.Math Elk.Core.Util

namespace PolylineSelfLoopRouter

/-- `TOLERANCE`. -/
def TOLERANCE : Float := 0.01

/-- `POLYLINE_SELF_LOOP_CORNER_DISTANCE` (`self_loop_router.rs`). -/
def POLYLINE_SELF_LOOP_CORNER_DISTANCE : Float := 10.0

/-- `near_zero_to_zero(vector)`. -/
def nearZeroToZero (v : KVector) : KVector :=
  let x := if v.x ≥ -TOLERANCE && v.x ≤ TOLERANCE then fl0p0 else v.x
  let y := if v.y ≥ -TOLERANCE && v.y ≤ TOLERANCE then fl0p0 else v.y
  ⟨x, y⟩

/-- `cutCorners(bendPoints, distance)`: two points per inner point of the chain (Java's `assert`s
are not enabled at run time; see the module doc). -/
def cutCorners (bendPoints : KVectorChain) (distance : Float) : KVectorChain := Id.run do
  let mut result : KVectorChain := #[]
  for i in [1:bendPoints.size - 1] do
    let previous := bendPoints[i - 1]!
    let corner := bendPoints[i]!
    let next := bendPoints[i + 1]!
    let offset1 := nearZeroToZero (KVector.diff previous corner)
    let offset2 := nearZeroToZero (KVector.diff next corner)
    let mut effectiveDistance := distance
    effectiveDistance := javaMin effectiveDistance ((offset1.x + offset1.y).abs / fl2p0)
    effectiveDistance := javaMin effectiveDistance ((offset2.x + offset2.y).abs / fl2p0)
    let offset1 : KVector := ⟨offset1.x.signum * effectiveDistance, offset1.y.signum * effectiveDistance⟩
    let offset2 : KVector := ⟨offset2.x.signum * effectiveDistance, offset2.y.signum * effectiveDistance⟩
    result := result.push (offset1 + corner)
    result := result.push (offset2 + corner)
  return result

/-- `modify_bend_points` for `EdgeRouting::Polyline`: the chain source anchor, bend points, target
anchor with its corners cut. -/
def modifyBendPoints : BendPointModifier := fun m =>
  .ok (cutCorners (#[m.sourceAnchor] ++ m.bendPoints ++ #[m.targetAnchor]) POLYLINE_SELF_LOOP_CORNER_DISTANCE)

/-- The `PolylineSelfLoopRouter` (the orthogonal routing with `modifyBendPoints`). -/
def router : AbstractSelfLoopRouter :=
  { name := "PolylineSelfLoopRouter"
    routeSelfLoops := OrthogonalSelfLoopRouter.routeSelfLoopsWith modifyBendPoints }

end PolylineSelfLoopRouter

end Elk.Alg.Layered.Intermediate.Loops.Routing
