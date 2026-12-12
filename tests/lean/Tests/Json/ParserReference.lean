import Elk.Json.Value
import Elk.Json.Parser
/-!
# Reference copy of the original `StateT` JSON parser (tests only)

Number values come from `Elk.Json.Parser.strictNumber?` in strict mode (`-0` is `-0.0` like ELK Java);
everything else is the old parser.

`Tests.Json.ParserFuzz` compares `Elk.Json.parse` against it: values, error messages and error
positions must agree. Kept verbatim apart from the namespace.

Strict RFC 8259 parser over the UTF-8 bytes of the input. (Its lenient mode, elk-rs'
`preprocess_lenient_json` + `json5`, went with `Elk.Json.parse`'s: lenient JSON text is read like ELK
Java reads it, by the Gson port `Elk.Json.Gson`.)
-/
namespace Tests.Json.ParserReference

open Elk.Json

open Elk.Core.Util

namespace Parser

structure St where
  bytes : ByteArray
  pos : Nat := 0

abbrev M := StateT St (Except ParseError)

@[inline] private def fail {α : Type} (msg : String) : M α := do
  throw { pos := (← get).pos, message := msg }

@[inline] private def peek? : M (Option UInt8) := do
  let s ← get
  return if s.pos < s.bytes.size then some (s.bytes.get! s.pos) else none

@[inline] private def peekAt? (off : Nat) : M (Option UInt8) := do
  let s ← get
  return if s.pos + off < s.bytes.size then some (s.bytes.get! (s.pos + off)) else none

@[inline] private def advance (n : Nat := 1) : M Unit := modify fun s => { s with pos := s.pos + n }


private def b (c : Char) : UInt8 := c.toNat.toUInt8

private def isWs (x : UInt8) : Bool := x == b ' ' || x == b '\t' || x == b '\n' || x == b '\r'

private def isDigit (x : UInt8) : Bool := x >= b '0' && x <= b '9'

private def isIdentStart (x : UInt8) : Bool :=
  (x >= b 'a' && x <= b 'z') || (x >= b 'A' && x <= b 'Z') || x == b '_' || x == b '$'

private def isIdentChar (x : UInt8) : Bool := isIdentStart x || isDigit x

/-- Skips whitespace. -/
private partial def skipWs : M Unit := do
  match ← peek? with
  | some x =>
    if isWs x then
      advance
      skipWs
    else pure ()
  | none => pure ()

private def expectByte (c : Char) : M Unit := do
  match ← peek? with
  | some x => if x == b c then advance else fail s!"expected '{c}'"
  | none => fail s!"expected '{c}' but reached end of input"

private def hexVal (x : UInt8) : Option Nat :=
  if isDigit x then some (x.toNat - '0'.toNat)
  else if x >= b 'a' && x <= b 'f' then some (x.toNat - 'a'.toNat + 10)
  else if x >= b 'A' && x <= b 'F' then some (x.toNat - 'A'.toNat + 10)
  else none

private def parseHex4 : M Nat := do
  let mut v := 0
  for _ in [0:4] do
    match ← peek? with
    | some x =>
      match hexVal x with
      | some h =>
        v := v * 16 + h
        advance
      | none => fail "invalid \\u escape"
    | none => fail "unterminated \\u escape"
  return v

private def pushChar (buf : ByteArray) (code : Nat) : ByteArray :=
  buf ++ (String.singleton (Char.ofNat code)).toUTF8

/-- Parses a string literal starting at the opening quote. -/
private partial def parseStringLit : M String := do
  let some q ← peek? | fail "expected string"
  if q != b '"' then fail "expected string"
  advance
  let mut buf : ByteArray := ByteArray.empty
  let mut done := false
  while !done do
    match ← peek? with
    | none => fail "unterminated string"
    | some x =>
      if x == q then
        advance
        done := true
      else if x == b '\\' then
        advance
        match ← peek? with
        | none => fail "unterminated escape"
        | some e =>
          advance
          if e == b '"' then buf := buf.push (b '"')
          else if e == b '\\' then buf := buf.push (b '\\')
          else if e == b '/' then buf := buf.push (b '/')
          else if e == b 'b' then buf := buf.push 8
          else if e == b 'f' then buf := buf.push 12
          else if e == b 'n' then buf := buf.push (b '\n')
          else if e == b 'r' then buf := buf.push (b '\r')
          else if e == b 't' then buf := buf.push (b '\t')
          else if e == b 'u' then
            let hi ← parseHex4
            if hi >= 0xD800 && hi <= 0xDBFF then
              -- surrogate pair
              if (← peek?) == some (b '\\') && (← peekAt? 1) == some (b 'u') then
                let p0 := (← get).pos
                advance 2
                let lo ← parseHex4
                if lo >= 0xDC00 && lo <= 0xDFFF then
                  buf := pushChar buf (0x10000 + ((hi - 0xD800) <<< 10) + (lo - 0xDC00))
                else
                  -- a lone high surrogate; the next escape is read again
                  buf := pushChar buf 0xFFFD
                  modify fun st => { st with pos := p0 }
              else buf := pushChar buf 0xFFFD
            else if hi >= 0xDC00 && hi <= 0xDFFF then buf := pushChar buf 0xFFFD
            else buf := pushChar buf hi
          else fail "invalid escape sequence"
      else if x < 0x20 then fail "control character in string"
      else
        buf := buf.push x
        advance
  match String.fromUTF8? buf with
  | some s => return s
  | none => fail "invalid UTF-8 in string"

/-- Parses a number lexeme. -/
private partial def parseNumber : M Number := do
  let start := (← get).pos
  let mut isFloat := false
  -- sign
  match ← peek? with
  | some x =>
    if x == b '-' then advance
  | none => pure ()
  -- integer part (a leading zero may not be followed by more digits)
  let mut intDigits := 0
  if (← peek?) == some (b '0') && (← peekAt? 1).any isDigit then fail "invalid number: leading zero"
  while (← peek?).any isDigit do
    advance
    intDigits := intDigits + 1
  -- fraction
  if (← peek?) == some (b '.') then
    let next ← peekAt? 1
    if next.any isDigit then
      isFloat := true
      advance
      while (← peek?).any isDigit do advance
    else if intDigits == 0 then fail "invalid number"
    else fail "invalid number"
  if intDigits == 0 && !isFloat then fail "invalid number"
  -- exponent
  match ← peek? with
  | some x =>
    if x == b 'e' || x == b 'E' then
      isFloat := true
      advance
      match ← peek? with
      | some y =>
        if y == b '+' || y == b '-' then advance
      | none => pure ()
      let mut expDigits := 0
      while (← peek?).any isDigit do
        advance
        expDigits := expDigits + 1
      if expDigits == 0 then fail "invalid exponent"
  | none => pure ()
  let s ← get
  let lexeme := String.fromUTF8! (s.bytes.extract start s.pos)
  -- values come from the new parser (`-0` as `-0.0`); the reference keeps the grammar, error
  -- messages and positions
  match Elk.Json.Parser.strictNumber? lexeme with
  | some n => return n
  | none => fail "invalid number"

private def matchLiteral (lit : String) : M Bool := do
  let s ← get
  let bs := lit.toUTF8
  if s.pos + bs.size <= s.bytes.size && s.bytes.extract s.pos (s.pos + bs.size) == bs then
    -- must not be followed by an identifier character
    let next := if s.pos + bs.size < s.bytes.size then some (s.bytes.get! (s.pos + bs.size)) else none
    if next.any isIdentChar then return false
    advance bs.size
    return true
  else return false

mutual

partial def parseValue : M Value := do
  skipWs
  match ← peek? with
  | none => fail "unexpected end of input"
  | some x =>
    if x == b '{' then parseObject
    else if x == b '[' then parseArray
    else if x == b '"' then return .str (← parseStringLit)
    else if x == b '-' || x == b '+' || x == b '.' || isDigit x then return .num (← parseNumber)
    else if ← matchLiteral "true" then return .bool true
    else if ← matchLiteral "false" then return .bool false
    else if ← matchLiteral "null" then return .null
    else fail "unexpected character"

partial def parseArray : M Value := do
  expectByte '['
  let mut xs : Array Value := #[]
  skipWs
  if (← peek?) == some (b ']') then
    advance
    return .arr xs
  let mut done := false
  while !done do
    xs := xs.push (← parseValue)
    skipWs
    match ← peek? with
    | some x =>
      if x == b ',' then
        advance
        skipWs
      else if x == b ']' then
        advance
        done := true
      else fail "expected ',' or ']'"
    | none => fail "unterminated array"
  return .arr xs

partial def parseObject : M Value := do
  expectByte '{'
  let mut kvs : Array (String × Value) := #[]
  skipWs
  if (← peek?) == some (b '}') then
    advance
    return .obj kvs
  let mut done := false
  while !done do
    skipWs
    let key ← match ← peek? with
      | some x =>
        if x == b '"' then parseStringLit
        else fail "expected object key"
      | none => fail "unterminated object"
    skipWs
    expectByte ':'
    let v ← parseValue
    kvs := kvs.push (key, v)
    skipWs
    match ← peek? with
    | some x =>
      if x == b ',' then
        advance
        skipWs
      else if x == b '}' then
        advance
        done := true
      else fail "expected ',' or '}'"
    | none => fail "unterminated object"
  return .obj kvs

end

/-- Parses a complete document; trailing content (other than whitespace/comments) is an error. -/
def parseDocument : M Value := do
  let v ← parseValue
  skipWs
  if (← peek?).isSome then fail "trailing characters"
  return v

end Parser

/-- Parses a JSON document. -/
def parse (text : String) : Except ParseError Value :=
  match (Parser.parseDocument).run { bytes := text.toUTF8 } with
  | .ok (v, _) => .ok v
  | .error e => .error e

/-- `parse` with the error rendered as a string. -/
def parseString (text : String) : Except String Value :=
  match parse text with
  | .ok v => .ok v
  | .error e => .error (toString e)

end Tests.Json.ParserReference
