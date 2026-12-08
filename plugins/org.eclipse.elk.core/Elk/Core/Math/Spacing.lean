import Elk.Core.Util.Java
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.core.math.{Spacing, ElkPadding, ElkMargin}`

Four-sided spacings. `ElkPadding` and `ElkMargin` are distinct types (they are
distinct layout option types) with identical structure.
-/

namespace Elk.Core.Math

open Elk.Core.Util

/-- Generic four-sided spacing (`Spacing`). -/
structure Spacing where
  top : Float := 0
  right : Float := 0
  bottom : Float := 0
  left : Float := 0
  deriving Repr, Inhabited, BEq

/-- Space between a node border and its content (`ElkPadding`). -/
structure ElkPadding where
  top : Float := 0
  right : Float := 0
  bottom : Float := 0
  left : Float := 0
  deriving Repr, Inhabited, BEq

/-- Space around a node (`ElkMargin`). -/
structure ElkMargin where
  top : Float := 0
  right : Float := 0
  bottom : Float := 0
  left : Float := 0
  deriving Repr, Inhabited, BEq

/-- Java `String.split(regex)` (limit `0`) after splitting: trailing empty strings are removed. -/
private def dropTrailingEmpty (parts : List String) : List String :=
  (parts.reverse.dropWhile (·.isEmpty)).reverse

/-- Java `Spacing.parse(string)` on a new spacing (all sides `0`): leading `([{"'` and blanks
and trailing `)]}"'` and blanks are skipped, the rest is split at `,` and `;` into `key=value`
pairs; `top`, `left`, `bottom` and `right` are set (a later pair wins), other keys are ignored.
A token that is not exactly one `key=value` pair (`top=`, `a=b=c`, an empty token between two
separators) is an `IllegalArgumentException`, like a value that is not a number. Nothing left
after the skipping gives all `0`. Returns `(top, right, bottom, left)`. -/
def parseSpacing (s : String) : Except String (Float × Float × Float × Float) := do
  let chars := s.toList.toArray
  let isDelim (c : Char) (delims : String) : Bool := delims.any (· == c)
  let mut start := 0
  while start < chars.size && isDelim chars[start]! "([{\"' \t\r\n" do
    start := start + 1
  let mut stop := chars.size
  while stop > 0 && isDelim chars[stop - 1]! ")]}\"' \t\r\n" do
    stop := stop - 1
  let mut top := fl0p0
  let mut right := fl0p0
  let mut bottom := fl0p0
  let mut left := fl0p0
  if start < stop then
    let body := String.ofList (chars.extract start stop).toList
    -- `split(",|;")`, then `token.split("=")`
    for token in dropTrailingEmpty ((body.replace ";" ",").splitOn ",") do
      match dropTrailingEmpty (token.splitOn "=") with
      | [k, v] =>
        let key := k.jtrim
        let value ← match parseFloat? v.jtrim with
          | some f => pure f
          | none => throw s!"java.lang.IllegalArgumentException: The given string contains parts that cannot be parsed as numbers.java.lang.NumberFormatException: For input string: \"{v.jtrim}\""
        if key == "top" then top := value
        else if key == "left" then left := value
        else if key == "bottom" then bottom := value
        else if key == "right" then right := value
      | _ => throw s!"java.lang.IllegalArgumentException: Expecting a list of key-value pairs."
  return (top, right, bottom, left)

/-- Java `Spacing.toString()`: `[top=1.0,left=2.0,bottom=3.0,right=4.0]`
(Rust `spacing_to_string` order). -/
def spacingToString (top left bottom right : Float) : String :=
  s!"[top={Float.toRustDisplay top},left={Float.toRustDisplay left},bottom={Float.toRustDisplay bottom},right={Float.toRustDisplay right}]"

namespace Spacing
def ofValues (top right bottom left : Float) : Spacing := ⟨top, right, bottom, left⟩
@[inline] def horizontal (s : Spacing) : Float := s.left + s.right
@[inline] def vertical (s : Spacing) : Float := s.top + s.bottom
def setLeftRight (s : Spacing) (v : Float) : Spacing := { s with left := v, right := v }
def setTopBottom (s : Spacing) (v : Float) : Spacing := { s with top := v, bottom := v }
instance : ToString Spacing := ⟨fun s => spacingToString s.top s.left s.bottom s.right⟩
end Spacing

namespace ElkPadding
/-- `new ElkPadding(any)`. -/
def ofAny (any : Float) : ElkPadding := ⟨any, any, any, any⟩
/-- `new ElkPadding(leftRight, topBottom)`. -/
def ofSides (leftRight topBottom : Float) : ElkPadding := ⟨topBottom, leftRight, topBottom, leftRight⟩
/-- `new ElkPadding(top, right, bottom, left)`. -/
def ofValues (top right bottom left : Float) : ElkPadding := ⟨top, right, bottom, left⟩
@[inline] def horizontal (p : ElkPadding) : Float := p.left + p.right
@[inline] def vertical (p : ElkPadding) : Float := p.top + p.bottom
def toSpacing (p : ElkPadding) : Spacing := ⟨p.top, p.right, p.bottom, p.left⟩
def parse (s : String) : Except String ElkPadding := do
  let (t, r, b, l) ← parseSpacing s
  return ⟨t, r, b, l⟩
instance : ToString ElkPadding := ⟨fun p => spacingToString p.top p.left p.bottom p.right⟩
end ElkPadding

namespace ElkMargin
def ofAny (any : Float) : ElkMargin := ⟨any, any, any, any⟩
def ofSides (leftRight topBottom : Float) : ElkMargin := ⟨topBottom, leftRight, topBottom, leftRight⟩
def ofValues (top right bottom left : Float) : ElkMargin := ⟨top, right, bottom, left⟩
@[inline] def horizontal (m : ElkMargin) : Float := m.left + m.right
@[inline] def vertical (m : ElkMargin) : Float := m.top + m.bottom
def toSpacing (m : ElkMargin) : Spacing := ⟨m.top, m.right, m.bottom, m.left⟩
def parse (s : String) : Except String ElkMargin := do
  let (t, r, b, l) ← parseSpacing s
  return ⟨t, r, b, l⟩
instance : ToString ElkMargin := ⟨fun m => spacingToString m.top m.left m.bottom m.right⟩
end ElkMargin

end Elk.Core.Math
