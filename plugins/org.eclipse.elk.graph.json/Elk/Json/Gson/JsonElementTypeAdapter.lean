import Std.Data.HashMap
import Elk.Json.Gson.JsonReader
/-!
# Gson 2.15.0 `com.google.gson.internal.bind.JsonElementTypeAdapter`

`read(JsonReader)`: the iterative tree builder that `new Gson().getAdapter(JsonElement.class)`
returns, the one ELK Java's `ElkGraphJson.forGraph(String).toElk()` reads a graph with. A string
token is a `JsonPrimitive(String)` (`.str`, also for unquoted literals such as `NaN`), a number token
a `JsonPrimitive(LazilyParsedNumber)` (`.num`, which keeps the lexeme, `Number.dec`), and
`JsonObject.add` is `LinkedTreeMap.put`: a repeated member name replaces the value at the position of
its first occurrence. Exactly one JSON value is read; the text after it is never looked at.
-/
namespace Elk.Json.Gson

open JsonReader

/-- A container being filled: a `JsonArray`, or a `JsonObject` with the index of each member name. -/
inductive Frame where
  | arr (items : Array Value)
  | obj (members : Array (String × Value)) (index : Std.HashMap String Nat)

namespace JsonElementTypeAdapter

/-- The `JsonPrimitive(LazilyParsedNumber(lexeme))` of a number token. -/
def numberOfLexeme (lexeme : String) : Number :=
  match Parser.strictNumber? lexeme with
  | some n => n
  | none => .dec (Elk.Core.Util.strtodUnchecked lexeme) lexeme

/-- `tryBeginNesting(in, peeked)`. -/
def tryBeginNesting (tok : JsonToken) : ReaderM (Option Frame) := do
  match tok with
  | .beginArray =>
    beginArray
    return some (.arr #[])
  | .beginObject =>
    beginObject
    return some (.obj #[] {})
  | _ => return none

/-- `readTerminal(in, peeked)` (the other tokens cannot occur where `read` calls it). -/
def readTerminal (tok : JsonToken) : ReaderM Value := do
  match tok with
  | .number => return .num (numberOfLexeme (← nextString))
  | .boolean => return .bool (← nextBoolean)
  | .null =>
    nextNull
    return .null
  | _ => return .str (← nextString)

/-- `JsonArray.add(value)` / `JsonObject.add(name, value)` (`LinkedTreeMap.put`). -/
def add (f : Frame) (name : String) (v : Value) : Frame :=
  match f with
  | .arr xs => .arr (xs.push v)
  | .obj ms idx =>
    match idx[name]? with
    | some i => .obj (ms.set! i (name, v)) idx
    | none => .obj (ms.push (name, v)) (idx.insert name ms.size)

/-- The finished element of a frame. -/
def close : Frame → Value
  | .arr xs => .arr xs
  | .obj ms _ => .obj ms

/-- The innermost enclosing container and the stack without it. Not inlined, so that `stack.pop`
releases the stack's reference to the parent before the caller adds to it: the parent is then
unique and `add` pushes in place (a shared parent would copy its member array once per closed
child, quadratic in the number of containers in one array or object). -/
@[noinline] def popParent (stack : Array (Frame × String)) : Option ((Frame × String) × Array (Frame × String)) :=
  match stack.back? with
  | none => none
  | some top => some (top, stack.pop)

/-- The loop of `read`: fills `cur` (to be added to its parent under `curName`) with the elements
`hasNext` reports, then closes it; `stack` holds the enclosing containers. -/
partial def readLoop (cur : Frame) (curName : String) (stack : Array (Frame × String)) : ReaderM Value := do
  if ← hasNext then
    let name ← match cur with
      | .obj .. => nextName
      | .arr _ => pure ""
    let tok ← peek
    match ← tryBeginNesting tok with
    | some f => readLoop f name (stack.push (cur, curName))
    | none =>
      let v ← readTerminal tok
      readLoop (add cur name v) curName stack
  else
    match cur with
    | .arr _ => endArray
    | .obj .. => endObject
    let v := close cur
    match popParent stack with
    | none => return v
    | some ((parent, parentName), rest) => readLoop (add parent curName v) parentName rest

/-- `read(in)`: one JSON value. -/
def read : ReaderM Value := do
  let tok ← peek
  match ← tryBeginNesting tok with
  | none => readTerminal tok
  | some f => readLoop f "" #[]

end JsonElementTypeAdapter

end Elk.Json.Gson
