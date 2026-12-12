import Elk.Json.Value
import Elk.Core.Exceptions
/-!
# Gson 2.15.0 `com.google.gson.JsonElement` (with `JsonPrimitive`, `JsonArray`, `JsonNull`)

What ELK Java's `JsonAdapter`/`JsonImporter` observe of a JSON element besides its structure:

* `toString()` (`toJsonString`): compact JSON through a lenient `JsonWriter` (not HTML-safe): numbers
  as their lexeme, strings with `JsonWriter.string`'s escapes, `null` members written. It is the text
  of `Not a JSON Object: …` and of the importer's `Id must be a string or an integer: '…'.`
* `getAsString()` and `getAsDouble()` (`getAsString`, `getAsDouble`) with their exceptions:
  `UnsupportedOperationException` with the class name for `JsonNull`/`JsonObject`, a `JsonArray`
  delegates to its only element (`IllegalStateException: Array must have size 1, but has size N`
  otherwise), and `getAsDouble` of a string or boolean is `Double.parseDouble` of its text
  (`NumberFormatException`).
-/
namespace Elk.Json.Gson

open Elk.Core.Util

/-- `java.lang.NumberFormatException`. -/
def numberFormatExceptionClass : String := "java.lang.NumberFormatException"

/-- A Java exception (class and message) of an accessor. -/
structure JavaError where
  cls : String
  message : String

/-- `Throwable.toString()`. -/
def JavaError.render (e : JavaError) : String := s!"{e.cls}: {e.message}"

private def hexDigit (n : Nat) : Char := "0123456789abcdef".toList.getD n '0'

/-- `JsonWriter.string(value)` without HTML-safe escapes: `"` and `\` escaped, `\t \b \n \r \f` as
two-character escapes, the other control characters as `\u00xx`, U+2028 and U+2029 as ` `,
` `. -/
def appendQuoted (out : String) (s : String) : String :=
  let out := s.foldl (init := out.push '"') fun out ch =>
    let v := ch.toNat
    if ch == '"' then out ++ "\\\""
    else if ch == '\\' then out ++ "\\\\"
    else if ch == '\t' then out ++ "\\t"
    else if v == 8 then out ++ "\\b"
    else if ch == '\n' then out ++ "\\n"
    else if ch == '\r' then out ++ "\\r"
    else if v == 12 then out ++ "\\f"
    else if v < 0x20 then ((out ++ "\\u00").push (hexDigit (v / 16))).push (hexDigit (v % 16))
    else if v == 0x2028 then out ++ "\\u2028"
    else if v == 0x2029 then out ++ "\\u2029"
    else out.push ch
  out.push '"'

/-- `JsonElement.toString()`, appended to `out`. -/
partial def appendJson (out : String) : Value → String
  | .null => out ++ "null"
  | .bool b => out ++ (if b then "true" else "false")
  | .num n => out ++ n.toJavaString
  | .str s => appendQuoted out s
  | .arr xs =>
    let (out, _) := xs.foldl (init := (out.push '[', true)) fun (out, first) x =>
      (appendJson (if first then out else out.push ',') x, false)
    out.push ']'
  | .obj kvs =>
    let (out, _) := kvs.foldl (init := (out.push '{', true)) fun (out, first) (k, v) =>
      (appendJson ((appendQuoted (if first then out else out.push ',') k).push ':') v, false)
    out.push '}'

/-- `JsonElement.toString()`. -/
def toJsonString (v : Value) : String := appendJson "" v

/-- `getAsString()`. -/
partial def getAsString : Value → Except JavaError String
  | .str s => .ok s
  | .num n => .ok n.toJavaString
  | .bool b => .ok (if b then "true" else "false")
  | .null => .error { cls := Elk.Core.unsupportedOperationExceptionClass, message := "JsonNull" }
  | .obj _ => .error { cls := Elk.Core.unsupportedOperationExceptionClass, message := "JsonObject" }
  | .arr xs =>
    if h : xs.size = 1 then getAsString xs[0]
    else .error { cls := Elk.Core.illegalStateExceptionClass,
                  message := s!"Array must have size 1, but has size {xs.size}" }

/-- `Double.parseDouble(s)` with its `NumberFormatException` (`FloatingDecimal.readJavaFormatString`:
the message shows the trimmed text). -/
def parseDouble (s : String) : Except JavaError Float :=
  match parseJavaDouble? s with
  | some f => .ok f
  | none =>
    let t := String.jtrim s
    .error { cls := numberFormatExceptionClass,
             message := if t.isEmpty then "empty String" else s!"For input string: \"{t}\"" }

/-- `getAsDouble()`. -/
partial def getAsDouble : Value → Except JavaError Float
  | .num n => .ok n.toFloat
  | .str s => parseDouble s
  | .bool b => parseDouble (if b then "true" else "false")
  | .null => .error { cls := Elk.Core.unsupportedOperationExceptionClass, message := "JsonNull" }
  | .obj _ => .error { cls := Elk.Core.unsupportedOperationExceptionClass, message := "JsonObject" }
  | .arr xs =>
    if h : xs.size = 1 then getAsDouble xs[0]
    else .error { cls := Elk.Core.illegalStateExceptionClass,
                  message := s!"Array must have size 1, but has size {xs.size}" }

/-- `getAsJsonObject()`'s failure on a non-object `v`. -/
def notAnObject (v : Value) : JavaError :=
  { cls := Elk.Core.illegalStateExceptionClass, message := "Not a JSON Object: " ++ toJsonString v }

/-- `getAsJsonArray()`'s failure on a non-array `v`. -/
def notAnArray (v : Value) : JavaError :=
  { cls := Elk.Core.illegalStateExceptionClass, message := "Not a JSON Array: " ++ toJsonString v }

/-- `String.hashCode()` (over the UTF-16 code units). -/
def javaStringHash (s : String) : UInt32 :=
  s.foldl (init := 0) fun h ch =>
    let v := ch.toNat
    if v < 0x10000 then h * 31 + v.toUInt32
    else
      let w := v - 0x10000
      (h * 31 + (0xD800 + w / 0x400).toUInt32) * 31 + (0xDC00 + w % 0x400).toUInt32

/-- `Double.hashCode(d)` (`doubleToLongBits`: one NaN, `-0.0` differs from `0.0`). -/
def javaDoubleHash (d : Float) : UInt32 :=
  let bits := if d != d then 0x7ff8000000000000 else d.toBits
  (bits ^^^ (bits >>> 32)).toUInt32

/-- Gson 2.15 `JsonPrimitive.hashOfDoubleValue(d)`: `Long.hashCode((long) d)` when `d` equals its
`long` cast (an integral value, `-0.0` included, so that equal numbers hash alike), else
`Double.hashCode(d)`. -/
def hashOfDoubleValue (d : Float) : UInt32 :=
  let l := d.toInt64   -- Java `(long) d`: truncation, saturating, NaN → 0
  if l.toFloat == d then
    let bits := l.toUInt64
    (bits ^^^ (bits >>> 32)).toUInt32
  else javaDoubleHash d

/-- `JsonElement.hashCode()`: `JsonObject` the sum of `key.hashCode() ^ value.hashCode()`
(`AbstractMap`), `JsonArray` the `List` hash, a number primitive (a `LazilyParsedNumber`) the
`hashOfDoubleValue` of its double. `JsonNull.hashCode()` is the identity hash of the class, a
constant here (it only meets itself at equal positions of equal elements). -/
partial def hashCode : Value → UInt32
  | .null => 0x4a534e55
  | .bool b => if b then 1231 else 1237
  | .num n => hashOfDoubleValue n.toFloat
  | .str s => javaStringHash s
  | .arr xs => xs.foldl (init := 1) fun h x => h * 31 + hashCode x
  | .obj kvs => kvs.foldl (init := 0) fun h (k, v) => h + (javaStringHash k ^^^ hashCode v)

/-- `JsonElement.equals(other)`: objects as maps (member order ignored), arrays in order, numbers by
their double (`0.0` equals `-0.0`, NaN equals NaN), other primitives by value. -/
partial def equals : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b =>
    let x := a.toFloat
    let y := b.toFloat
    x == y || (x != x && y != y)
  | .str a, .str b => a == b
  | .arr xs, .arr ys => xs.size == ys.size && (xs.zip ys).all fun (x, y) => equals x y
  | .obj as, .obj bs =>
    as.size == bs.size && as.all fun (k, v) =>
      match bs.find? (·.1 == k) with
      | some (_, w) => equals v w
      | none => false
  | _, _ => false

/-- The value with the arrays of one element that `getAsString`/`getAsDouble` look through
replaced by that element (`[["a"]]` is `"a"`). -/
partial def unwrapSingle : Value → Value
  | .arr xs => if h : xs.size = 1 then unwrapSingle xs[0] else .arr xs
  | v => v

end Elk.Json.Gson
