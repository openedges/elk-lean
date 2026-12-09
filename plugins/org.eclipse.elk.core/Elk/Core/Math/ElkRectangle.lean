import Elk.Core.Math.KVector
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.core.math.ElkRectangle`
-/

namespace Elk.Core.Math

open Elk.Core.Util

structure ElkRectangle where
  x : Float := 0
  y : Float := 0
  width : Float := 0
  height : Float := 0
  deriving Repr, Inhabited

/-- `ElkRectangle.equals`: `Objects.equals` on the boxed `Double` fields, i.e. `Double.equals`
(`0.0` and `-0.0` differ, NaN equals NaN). -/
instance : BEq ElkRectangle where
  beq a b := Float.equalsJava a.x b.x && Float.equalsJava a.y b.y &&
    Float.equalsJava a.width b.width && Float.equalsJava a.height b.height

namespace ElkRectangle

def ofValues (x y width height : Float) : ElkRectangle := ⟨x, y, width, height⟩

@[inline] def position (r : ElkRectangle) : KVector := ⟨r.x, r.y⟩
@[inline] def topLeft (r : ElkRectangle) : KVector := ⟨r.x, r.y⟩
@[inline] def topRight (r : ElkRectangle) : KVector := ⟨r.x + r.width, r.y⟩
@[inline] def bottomLeft (r : ElkRectangle) : KVector := ⟨r.x, r.y + r.height⟩
@[inline] def bottomRight (r : ElkRectangle) : KVector := ⟨r.x + r.width, r.y + r.height⟩
@[inline] def center (r : ElkRectangle) : KVector := ⟨r.x + r.width / fl2p0, r.y + r.height / fl2p0⟩
@[inline] def maxX (r : ElkRectangle) : Float := r.x + r.width
@[inline] def maxY (r : ElkRectangle) : Float := r.y + r.height

/-- `union(other)`: the smallest rectangle containing both, with Java's `Math.min`/`Math.max`
(`javaMin`/`javaMax`): a `NaN` coordinate or size of either rectangle makes the result `NaN`
(elk-rs `f64::min`/`f64::max` ignored it). -/
def union (r o : ElkRectangle) : ElkRectangle :=
  let x1 := javaMin r.x o.x
  let y1 := javaMin r.y o.y
  let x2 := javaMax (r.x + r.width) (o.x + o.width)
  let y2 := javaMax (r.y + r.height) (o.y + o.height)
  let (x1, x2) := if x2 < x1 then (x2, x1) else (x1, x2)
  let (y1, y2) := if y2 < y1 then (y2, y1) else (y1, y2)
  ⟨x1, y1, x2 - x1, y2 - y1⟩

/-- `move(offset)`. -/
@[inline] def moveBy (r : ElkRectangle) (o : KVector) : ElkRectangle := { r with x := r.x + o.x, y := r.y + o.y }

/-- `intersects(rect)`: strict overlap test. -/
def intersects (r o : ElkRectangle) : Bool :=
  r.x < o.x + o.width && r.x + r.width > o.x && r.y + r.height > o.y && r.y < o.y + o.height

instance : ToString ElkRectangle :=
  ⟨fun r => s!"Rect[x={Float.toRustDisplay r.x},y={Float.toRustDisplay r.y},w={Float.toRustDisplay r.width},h={Float.toRustDisplay r.height}]"⟩

end ElkRectangle

end Elk.Core.Math
