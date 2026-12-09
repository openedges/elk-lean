import Elk.Core.Util.FastFloat
import Elk.Core.Util.Java
/-!
# `org.eclipse.elk.alg.common.compaction.oned.CompareFuzzy`

Fuzzy floating point comparisons with the fixed tolerance `0.0001`. Like Java (and the layered
copy `org.eclipse.elk.alg.layered.compaction.oned.CompareFuzzy`), they are Guava's
`DoubleMath.fuzzyEquals`/`fuzzyCompare`: equal infinities are equal, two NaNs are equal, and a NaN is
greater than any other value (elk-rs `compare_fuzzy.rs` uses `d1 - d2 > TOLERANCE`, which is
false for every NaN and for equal infinities).
-/
namespace Elk.Alg.Common.Compaction.OneD

namespace CompareFuzzy

/-- `CompareFuzzy.TOLERANCE`. -/
def TOLERANCE : Float := 0.0001

/-- `CompareFuzzy.eq(d1, d2)`: `DoubleMath.fuzzyEquals(d1, d2, TOLERANCE)`. -/
@[inline] def eq (d1 d2 : Float) : Bool := Elk.Core.Util.DoubleMath.fuzzyEquals d1 d2 TOLERANCE

/-- `CompareFuzzy.gt(d1, d2)`: `DoubleMath.fuzzyCompare(d1, d2, TOLERANCE) > 0`. -/
@[inline] def gt (d1 d2 : Float) : Bool := Elk.Core.Util.DoubleMath.fuzzyCompare d1 d2 TOLERANCE > 0

/-- `CompareFuzzy.lt(d1, d2)`: `DoubleMath.fuzzyCompare(d1, d2, TOLERANCE) < 0`. -/
@[inline] def lt (d1 d2 : Float) : Bool := Elk.Core.Util.DoubleMath.fuzzyCompare d1 d2 TOLERANCE < 0

/-- `CompareFuzzy.ge(d1, d2)`: `DoubleMath.fuzzyCompare(d1, d2, TOLERANCE) >= 0`. -/
@[inline] def ge (d1 d2 : Float) : Bool := Elk.Core.Util.DoubleMath.fuzzyCompare d1 d2 TOLERANCE >= 0

/-- `CompareFuzzy.le(d1, d2)`: `DoubleMath.fuzzyCompare(d1, d2, TOLERANCE) <= 0`. -/
@[inline] def le (d1 d2 : Float) : Bool := Elk.Core.Util.DoubleMath.fuzzyCompare d1 d2 TOLERANCE <= 0

end CompareFuzzy

end Elk.Alg.Common.Compaction.OneD
