import Elk.Json.Parser
/-!
# Gson 2.15.0 `com.google.gson.stream.JsonReader`

The pull parser ELK Java's text API reads a graph with (`ElkGraphJson.forGraph(String)`, see
`Elk.Json.ElkGraphJson`), ported for the two strictness levels that API uses: `LENIENT`
(`lenient(true)`, the default) and `LEGACY_STRICT` (`lenient(false)`). Only the methods that
`JsonElementTypeAdapter.read` calls are ported (`peek`, `hasNext`, `beginArray`/`endArray`,
`beginObject`/`endObject`, `nextName`, `nextString`, `nextBoolean`, `nextNull`), with the private
helpers they use (`doPeek`, `peekKeyword`, `peekNumber`, `isLiteral`, `nextQuotedValue`,
`nextUnquotedValue`, `readEscapeCharacter`, `nextNonWhitespace`, `skipTo`, `skipToEndOfLine`,
`consumeNonExecutePrefix`, `checkLenient`, `push`, `locationString`, `getPath`, `syntaxError`).

The input is the whole text as UTF-16 code units (Java `char`s: columns in messages count them).
Gson reads through a buffer of `BUFFER_SIZE` chars; with the whole text in memory every buffer
refill is a bounds check, except where Gson's behaviour depends on the buffer: a number of
`BUFFER_SIZE` or more characters is no number for Gson (`peekNumber`), and a byte order mark is
skipped only at the very start (`fillBuffer`). Errors carry the exception class and message
(`ReadError`), the messages are Gson's (`at line L column C path P`, the troubleshooting link).
-/
namespace Elk.Json.Gson

/-! ## Constants (`JsonReader.PEEKED_*`, `JsonScope`) -/

def PEEKED_NONE : Nat := 0
def PEEKED_BEGIN_OBJECT : Nat := 1
def PEEKED_END_OBJECT : Nat := 2
def PEEKED_BEGIN_ARRAY : Nat := 3
def PEEKED_END_ARRAY : Nat := 4
def PEEKED_TRUE : Nat := 5
def PEEKED_FALSE : Nat := 6
def PEEKED_NULL : Nat := 7
def PEEKED_SINGLE_QUOTED : Nat := 8
def PEEKED_DOUBLE_QUOTED : Nat := 9
def PEEKED_UNQUOTED : Nat := 10
def PEEKED_BUFFERED : Nat := 11
def PEEKED_SINGLE_QUOTED_NAME : Nat := 12
def PEEKED_DOUBLE_QUOTED_NAME : Nat := 13
def PEEKED_UNQUOTED_NAME : Nat := 14
def PEEKED_LONG : Nat := 15
def PEEKED_NUMBER : Nat := 16
def PEEKED_EOF : Nat := 17

/-- `com.google.gson.stream.JsonScope`. -/
def EMPTY_ARRAY : Nat := 1
def NONEMPTY_ARRAY : Nat := 2
def EMPTY_OBJECT : Nat := 3
def DANGLING_NAME : Nat := 4
def NONEMPTY_OBJECT : Nat := 5
def EMPTY_DOCUMENT : Nat := 6
def NONEMPTY_DOCUMENT : Nat := 7

/-- `JsonReader.DEFAULT_NESTING_LIMIT`. -/
def DEFAULT_NESTING_LIMIT : Nat := 255

/-- `JsonReader.BUFFER_SIZE`. -/
def BUFFER_SIZE : Nat := 1024

/-- `com.google.gson.stream.JsonToken`. -/
inductive JsonToken where
  | beginArray | endArray | beginObject | endObject | name | string | number | boolean | null
  | endDocument
  deriving BEq, Inhabited

/-- A failure of the reader: `MalformedJsonException` or `EOFException` with its message. -/
structure ReadError where
  /-- Fully qualified exception class. -/
  cls : String
  message : String

/-- `Throwable.toString()` of the error. -/
def ReadError.render (e : ReadError) : String := s!"{e.cls}: {e.message}"

/-- `com.google.gson.stream.MalformedJsonException`. -/
def malformedJsonExceptionClass : String := "com.google.gson.stream.MalformedJsonException"

/-- `java.io.EOFException`. -/
def eofExceptionClass : String := "java.io.EOFException"

/-- The state of a `JsonReader` (the fields of the Java class; `buf` is the whole input). -/
structure JsonReader where
  buf : Array UInt16
  /-- `strictness == Strictness.LENIENT` (otherwise `LEGACY_STRICT`). -/
  lenient : Bool
  pos : Nat := 0
  lineNumber : Nat := 0
  lineStart : Nat := 0
  peeked : Nat := PEEKED_NONE
  /-- Start and length of the number token `PEEKED_LONG`/`PEEKED_NUMBER` (both are read back as their
  lexeme: `Long.toString(peekedLong)` is the lexeme of a `PEEKED_LONG`). -/
  numberStart : Nat := 0
  numberLength : Nat := 0
  stack : Array Nat := #[EMPTY_DOCUMENT]
  pathNames : Array (Option String) := #[none]
  pathIndices : Array Nat := #[0]

/-- The reader monad. -/
abbrev ReaderM := StateT JsonReader (Except ReadError)

/-- The UTF-16 code units of `s` (Java's `String.toCharArray`). -/
def utf16Units (s : String) : Array UInt16 :=
  s.foldl (init := Array.emptyWithCapacity s.utf8ByteSize) fun acc c =>
    let v := c.toNat
    if v < 0x10000 then acc.push v.toUInt16
    else
      let w := v - 0x10000
      (acc.push (0xD800 + w / 0x400).toUInt16).push (0xDC00 + w % 0x400).toUInt16

/-- The string of the UTF-16 code units `us[b:e]`. A surrogate that is not part of a pair becomes
U+FFFD (a Lean string holds no surrogates; Java keeps the `char`). -/
def stringOfUnits (us : Array UInt16) (b e : Nat) : String := Id.run do
  let mut out := ""
  let mut i := b
  while i < e do
    let u := (us.getD i 0).toNat
    if u >= 0xD800 && u <= 0xDBFF && i + 1 < e then
      let lo := (us.getD (i + 1) 0).toNat
      if lo >= 0xDC00 && lo <= 0xDFFF then
        out := out.push (Char.ofNat (0x10000 + (u - 0xD800) * 0x400 + (lo - 0xDC00)))
        i := i + 2
        continue
    if u >= 0xD800 && u <= 0xDFFF then out := out.push '�'
    else out := out.push (Char.ofNat u)
    i := i + 1
  return out

namespace JsonReader

@[inline] private def c (x : Char) : UInt16 := x.toNat.toUInt16

@[inline] private def ci (x : Char) : Int := x.toNat

/-- The code unit at `i` (`0` past the end; callers check bounds first). -/
@[inline] private def unit (i : Nat) : ReaderM UInt16 := return (← get).buf.getD i 0

@[inline] private def size : ReaderM Nat := return (← get).buf.size

/-- `getPath()`. -/
def getPath : ReaderM String := do
  let s ← get
  let mut out := "$"
  for i in [0:s.stack.size] do
    let scope := s.stack.getD i 0
    if scope == EMPTY_ARRAY || scope == NONEMPTY_ARRAY then
      out := out ++ "[" ++ toString (s.pathIndices.getD i 0) ++ "]"
    else if scope == EMPTY_OBJECT || scope == DANGLING_NAME || scope == NONEMPTY_OBJECT then
      out := out ++ "." ++ ((s.pathNames.getD i none).getD "")
  return out

/-- `locationString()`. -/
def locationString : ReaderM String := do
  let s ← get
  return s!" at line {s.lineNumber + 1} column {s.pos + 1 - s.lineStart} path {← getPath}"

/-- `syntaxError(message)`: a `MalformedJsonException` with the location and the troubleshooting
link (`TroubleshootingGuide.createUrl("malformed-json")`). -/
def syntaxError {α : Type} (message : String) : ReaderM α := do
  throw { cls := malformedJsonExceptionClass,
          message := message ++ (← locationString) ++
            "\nSee https://github.com/google/gson/blob/main/Troubleshooting.md#malformed-json" }

/-- `checkLenient()`. -/
def checkLenient : ReaderM Unit := do
  if !(← get).lenient then
    syntaxError "Use JsonReader.setStrictness(Strictness.LENIENT) to accept malformed JSON"

/-- `isLiteral(c)`: whether `c` may be part of an unquoted literal (`/ \ ; # =` need `LENIENT`). -/
def isLiteral (x : UInt16) : ReaderM Bool := do
  if x == c '/' || x == c '\\' || x == c ';' || x == c '#' || x == c '=' then
    checkLenient
    return false
  if x == c '{' || x == c '}' || x == c '[' || x == c ']' || x == c ':' || x == c ',' ||
      x == c ' ' || x == c '\t' || x == c '\x0c' || x == c '\r' || x == c '\n' then
    return false
  return true

/-- `push(newTop)`, with the nesting limit check. -/
def push (newTop : Nat) : ReaderM Unit := do
  if (← get).stack.size - 1 >= DEFAULT_NESTING_LIMIT then
    throw { cls := malformedJsonExceptionClass,
            message := s!"Nesting limit {DEFAULT_NESTING_LIMIT} reached" ++ (← locationString) }
  modify fun s => { s with stack := s.stack.push newTop, pathNames := s.pathNames.push none,
                           pathIndices := s.pathIndices.push 0 }

@[inline] private def setTop (scope : Nat) : ReaderM Unit :=
  modify fun s => { s with stack := s.stack.set! (s.stack.size - 1) scope }

@[inline] private def incTopIndex : ReaderM Unit :=
  modify fun s =>
    let i := s.pathIndices.size - 1
    { s with pathIndices := s.pathIndices.set! i (s.pathIndices.getD i 0 + 1) }

/-- `skipToEndOfLine()`. -/
partial def skipToEndOfLine : ReaderM Unit := do
  let n ← size
  let s ← get
  if s.pos < n then
    let x ← unit s.pos
    set { s with pos := s.pos + 1 }
    if x == c '\n' then
      modify fun s => { s with lineNumber := s.lineNumber + 1, lineStart := s.pos }
    else if x == c '\r' then pure ()
    else skipToEndOfLine

/-- `skipTo("*/")`. -/
partial def skipToCommentEnd : ReaderM Bool := do
  let n ← size
  let s ← get
  if s.pos + 2 <= n then
    let x ← unit s.pos
    if x == c '\n' then
      set { s with lineNumber := s.lineNumber + 1, lineStart := s.pos + 1, pos := s.pos + 1 }
      skipToCommentEnd
    else if x == c '*' && (← unit (s.pos + 1)) == c '/' then return true
    else
      set { s with pos := s.pos + 1 }
      skipToCommentEnd
  else return false

/-- `nextNonWhitespace(throwOnEof)`: the next character that is no whitespace or comment (`-1` at
the end of the input without `throwOnEof`), consumed. -/
partial def nextNonWhitespace (throwOnEof : Bool) : ReaderM Int := do
  let n ← size
  let s ← get
  let p := s.pos
  if p >= n then
    if throwOnEof then
      throw { cls := eofExceptionClass, message := "End of input" ++ (← locationString) }
    else return -1
  let x ← unit p
  let p := p + 1
  if x == c '\n' then
    set { s with pos := p, lineNumber := s.lineNumber + 1, lineStart := p }
    nextNonWhitespace throwOnEof
  else if x == c ' ' || x == c '\r' || x == c '\t' then
    set { s with pos := p }
    nextNonWhitespace throwOnEof
  else if x == c '/' then
    set { s with pos := p }
    -- a final `/` is returned as it is
    if p == n then return x.toNat
    checkLenient
    let peek ← unit p
    if peek == c '*' then
      modify fun s => { s with pos := s.pos + 1 }
      if !(← skipToCommentEnd) then syntaxError "Unterminated comment"
      modify fun s => { s with pos := s.pos + 2 }
      nextNonWhitespace throwOnEof
    else if peek == c '/' then
      modify fun s => { s with pos := s.pos + 1 }
      skipToEndOfLine
      nextNonWhitespace throwOnEof
    else return x.toNat
  else if x == c '#' then
    set { s with pos := p }
    checkLenient
    skipToEndOfLine
    nextNonWhitespace throwOnEof
  else
    set { s with pos := p }
    return x.toNat

/-- `consumeNonExecutePrefix()`: skips the `)]}'` line that guards JSON against script inclusion
(its newline is not counted as a line). -/
def consumeNonExecutePrefix : ReaderM Unit := do
  let _ ← nextNonWhitespace true
  modify fun s => { s with pos := s.pos - 1 }
  let s ← get
  if s.pos + 5 > s.buf.size then return
  let p := s.pos
  if (← unit p) == c ')' && (← unit (p + 1)) == c ']' && (← unit (p + 2)) == c '}' &&
      (← unit (p + 3)) == c '\'' && (← unit (p + 4)) == c '\n' then
    set { s with pos := p + 5 }

/-- `peekKeyword()`: `true`, `false` or `null` in any letter case, not followed by a literal
character. -/
def peekKeyword : ReaderM Nat := do
  let s ← get
  let x ← unit s.pos
  let (keyword, keywordUpper, peeking) :=
    if x == c 't' || x == c 'T' then ("true", "TRUE", PEEKED_TRUE)
    else if x == c 'f' || x == c 'F' then ("false", "FALSE", PEEKED_FALSE)
    else if x == c 'n' || x == c 'N' then ("null", "NULL", PEEKED_NULL)
    else ("", "", PEEKED_NONE)
  if peeking == PEEKED_NONE then return PEEKED_NONE
  let n := s.buf.size
  let lower := keyword.toList.toArray
  let upper := keywordUpper.toList.toArray
  let length := lower.size
  for i in [0:length] do
    if s.pos + i >= n then return PEEKED_NONE
    let y ← unit (s.pos + i)
    if !(y == c (lower.getD i ' ') || y == c (upper.getD i ' ')) then return PEEKED_NONE
  if s.pos + length < n then
    if ← isLiteral (← unit (s.pos + length)) then return PEEKED_NONE
  modify fun s => { s with pos := s.pos + length, peeked := peeking }
  return peeking

/-- `Long.MIN_VALUE / 10`. -/
private def MIN_INCOMPLETE_INTEGER : Int := -922337203685477580

/-- `Long.MIN_VALUE`. -/
private def LONG_MIN : Int := -9223372036854775808

/-- `peekNumber()`: a number token (`PEEKED_LONG` or `PEEKED_NUMBER`), `PEEKED_NONE` when the
characters from `pos` are no complete number followed by a non-literal character. -/
def peekNumber : ReaderM Nat := do
  let s ← get
  let p := s.pos
  let n := s.buf.size
  let mut value : Int := 0
  let mut negative := false
  let mut fitsInLong := true
  -- NUMBER_CHAR_NONE 0, SIGN 1, DIGIT 2, DECIMAL 3, FRACTION_DIGIT 4, EXP_E 5, EXP_SIGN 6, EXP_DIGIT 7
  let mut last : Nat := 0
  let mut i := 0
  while true do
    if i == BUFFER_SIZE then return PEEKED_NONE
    if p + i == n then break
    let x ← unit (p + i)
    if x == c '-' then
      if last == 0 then
        negative := true
        last := 1
        i := i + 1
        continue
      else if last == 5 then
        last := 6
        i := i + 1
        continue
      return PEEKED_NONE
    else if x == c '+' then
      if last == 5 then
        last := 6
        i := i + 1
        continue
      return PEEKED_NONE
    else if x == c 'e' || x == c 'E' then
      if last == 2 || last == 4 then
        last := 5
        i := i + 1
        continue
      return PEEKED_NONE
    else if x == c '.' then
      if last == 2 then
        last := 3
        i := i + 1
        continue
      return PEEKED_NONE
    else
      if x < c '0' || x > c '9' then
        if !(← isLiteral x) then break
        return PEEKED_NONE
      let d : Int := (x - c '0').toNat
      if last == 1 || last == 0 then
        value := -d
        last := 2
      else if last == 2 then
        if fitsInLong && value == 0 then return PEEKED_NONE
        let newValue := value * 10 - d
        fitsInLong := fitsInLong &&
          (value > MIN_INCOMPLETE_INTEGER || (value == MIN_INCOMPLETE_INTEGER && newValue >= LONG_MIN))
        value := newValue
      else if last == 3 then last := 4
      else if last == 5 || last == 6 then last := 7
      i := i + 1
  if last == 2 && fitsInLong && (value != LONG_MIN || negative) && (value != 0 || !negative) then
    modify fun s => { s with numberStart := p, numberLength := i, peeked := PEEKED_LONG }
    return PEEKED_LONG
  else if last == 2 || last == 4 || last == 7 then
    modify fun s => { s with numberStart := p, numberLength := i, peeked := PEEKED_NUMBER }
    return PEEKED_NUMBER
  else return PEEKED_NONE

@[inline] private def setPeeked (p : Nat) : ReaderM Nat := do
  modify fun s => { s with peeked := p }
  return p

/-- `doPeek()`. -/
def doPeek : ReaderM Nat := do
  -- the stack is never empty (it starts with `EMPTY_DOCUMENT` and `pop` follows a `push`)
  let peekStack := (← get).stack.back?.getD EMPTY_DOCUMENT
  if peekStack == EMPTY_ARRAY then setTop NONEMPTY_ARRAY
  else if peekStack == NONEMPTY_ARRAY then
    -- look for a comma before the next element
    let x ← nextNonWhitespace true
    if x == ci ']' then return ← setPeeked PEEKED_END_ARRAY
    else if x == ci ';' then checkLenient
    else if x == ci ',' then pure ()
    else syntaxError "Unterminated array"
  else if peekStack == EMPTY_OBJECT || peekStack == NONEMPTY_OBJECT then
    setTop DANGLING_NAME
    -- look for a comma before the next element
    if peekStack == NONEMPTY_OBJECT then
      let x ← nextNonWhitespace true
      if x == ci '}' then return ← setPeeked PEEKED_END_OBJECT
      else if x == ci ';' then checkLenient
      else if x == ci ',' then pure ()
      else syntaxError "Unterminated object"
    let x ← nextNonWhitespace true
    if x == ci '"' then return ← setPeeked PEEKED_DOUBLE_QUOTED_NAME
    else if x == ci '\'' then
      checkLenient
      return ← setPeeked PEEKED_SINGLE_QUOTED_NAME
    else if x == ci '}' then
      if peekStack != NONEMPTY_OBJECT then return ← setPeeked PEEKED_END_OBJECT
      else syntaxError "Expected name"
    else
      checkLenient
      modify fun s => { s with pos := s.pos - 1 }  -- don't consume the first character of a name
      if ← isLiteral x.toNat.toUInt16 then return ← setPeeked PEEKED_UNQUOTED_NAME
      else syntaxError "Expected name"
  else if peekStack == DANGLING_NAME then
    setTop NONEMPTY_OBJECT
    -- look for a colon before the value
    let x ← nextNonWhitespace true
    if x == ci ':' then pure ()
    else if x == ci '=' then
      checkLenient
      let s ← get
      if s.pos < s.buf.size && (← unit s.pos) == c '>' then set { s with pos := s.pos + 1 }
    else syntaxError "Expected ':'"
  else if peekStack == EMPTY_DOCUMENT then
    if (← get).lenient then consumeNonExecutePrefix
    setTop NONEMPTY_DOCUMENT
  else if peekStack == NONEMPTY_DOCUMENT then
    let x ← nextNonWhitespace false
    if x == -1 then return ← setPeeked PEEKED_EOF
    checkLenient
    modify fun s => { s with pos := s.pos - 1 }
  let x ← nextNonWhitespace true
  if x == ci ']' && peekStack == EMPTY_ARRAY then return ← setPeeked PEEKED_END_ARRAY
  if x == ci ']' || x == ci ';' || x == ci ',' then
    -- in lenient mode, a 0-length literal in an array means `null`
    if peekStack == EMPTY_ARRAY || peekStack == NONEMPTY_ARRAY then
      checkLenient
      modify fun s => { s with pos := s.pos - 1 }
      return ← setPeeked PEEKED_NULL
    else syntaxError "Unexpected value"
  if x == ci '\'' then
    checkLenient
    return ← setPeeked PEEKED_SINGLE_QUOTED
  if x == ci '"' then return ← setPeeked PEEKED_DOUBLE_QUOTED
  if x == ci '[' then return ← setPeeked PEEKED_BEGIN_ARRAY
  if x == ci '{' then return ← setPeeked PEEKED_BEGIN_OBJECT
  modify fun s => { s with pos := s.pos - 1 }  -- don't consume the first character of a literal
  let result ← peekKeyword
  if result != PEEKED_NONE then return result
  let result ← peekNumber
  if result != PEEKED_NONE then return result
  if !(← isLiteral (← unit (← get).pos)) then syntaxError "Expected value"
  checkLenient
  setPeeked PEEKED_UNQUOTED

@[inline] private def peekedOrPeek : ReaderM Nat := do
  let p := (← get).peeked
  if p == PEEKED_NONE then doPeek else return p

/-- `peek()`. -/
def peek : ReaderM JsonToken := do
  let p ← peekedOrPeek
  return if p == PEEKED_BEGIN_OBJECT then .beginObject
    else if p == PEEKED_END_OBJECT then .endObject
    else if p == PEEKED_BEGIN_ARRAY then .beginArray
    else if p == PEEKED_END_ARRAY then .endArray
    else if p == PEEKED_SINGLE_QUOTED_NAME || p == PEEKED_DOUBLE_QUOTED_NAME || p == PEEKED_UNQUOTED_NAME then .name
    else if p == PEEKED_TRUE || p == PEEKED_FALSE then .boolean
    else if p == PEEKED_NULL then .null
    else if p == PEEKED_LONG || p == PEEKED_NUMBER then .number
    else if p == PEEKED_EOF then .endDocument
    else .string

/-- `hasNext()`. -/
def hasNext : ReaderM Bool := do
  let p ← peekedOrPeek
  return p != PEEKED_END_OBJECT && p != PEEKED_END_ARRAY && p != PEEKED_EOF

/-- `beginArray()` (after `peek()` returned `BEGIN_ARRAY`). -/
def beginArray : ReaderM Unit := do
  let _ ← peekedOrPeek
  push EMPTY_ARRAY
  modify fun s => { s with peeked := PEEKED_NONE }

/-- `endArray()` (after `hasNext()` returned `false` in an array). -/
def endArray : ReaderM Unit := do
  let _ ← peekedOrPeek
  modify fun s =>
    { s with stack := s.stack.pop, pathNames := s.pathNames.pop, pathIndices := s.pathIndices.pop,
             peeked := PEEKED_NONE }
  incTopIndex

/-- `beginObject()` (after `peek()` returned `BEGIN_OBJECT`). -/
def beginObject : ReaderM Unit := do
  let _ ← peekedOrPeek
  push EMPTY_OBJECT
  modify fun s => { s with peeked := PEEKED_NONE }

/-- `endObject()` (after `hasNext()` returned `false` in an object). -/
def endObject : ReaderM Unit := endArray

/-- `readEscapeCharacter()`: the code unit of an escape sequence after its backslash. -/
def readEscapeCharacter : ReaderM UInt16 := do
  let s ← get
  let n := s.buf.size
  if s.pos == n then syntaxError "Unterminated escape sequence"
  let escaped ← unit s.pos
  set { s with pos := s.pos + 1 }
  if escaped == c 'u' then
    let p := s.pos + 1
    if p + 4 > n then syntaxError "Unterminated escape sequence"
    let mut result : Nat := 0
    for i in [p:p + 4] do
      let x := (← unit i).toNat
      result := result * 16
      if x >= 48 && x <= 57 then result := result + (x - 48)
      else if x >= 97 && x <= 102 then result := result + (x - 87)
      else if x >= 65 && x <= 70 then result := result + (x - 55)
      else syntaxError ("Malformed Unicode escape \\u" ++ stringOfUnits s.buf p (p + 4))
    modify fun s => { s with pos := p + 4 }
    return result.toUInt16
  else if escaped == c 't' then return c '\t'
  else if escaped == c 'b' then return 8
  else if escaped == c 'n' then return c '\n'
  else if escaped == c 'r' then return c '\r'
  else if escaped == c 'f' then return 12
  else if escaped == c '\n' then
    modify fun s => { s with lineNumber := s.lineNumber + 1, lineStart := s.pos }
    return escaped
  else if escaped == c '\'' || escaped == c '"' || escaped == c '\\' || escaped == c '/' then
    return escaped
  else syntaxError "Invalid escape sequence"

/-- The loop of `nextQuotedValue`: the code units up to the closing `quote`. -/
partial def quotedUnits (quote : UInt16) (acc : Array UInt16) : ReaderM (Array UInt16) := do
  let s ← get
  if s.pos >= s.buf.size then syntaxError "Unterminated string"
  let x ← unit s.pos
  let p := s.pos + 1
  if x == quote then
    set { s with pos := p }
    return acc
  else if x == c '\\' then
    set { s with pos := p }
    let e ← readEscapeCharacter
    quotedUnits quote (acc.push e)
  else if x == c '\n' then
    set { s with pos := p, lineNumber := s.lineNumber + 1, lineStart := p }
    quotedUnits quote (acc.push x)
  else
    set { s with pos := p }
    quotedUnits quote (acc.push x)

/-- `nextQuotedValue(quote)`: the string up to the closing `quote` (whose opening quote was consumed). -/
def nextQuotedValue (quote : UInt16) : ReaderM String := do
  let units ← quotedUnits quote #[]
  return stringOfUnits units 0 units.size

/-- `nextUnquotedValue()`: the literal up to the next non-literal character. -/
def nextUnquotedValue : ReaderM String := do
  let s ← get
  let n := s.buf.size
  let mut i := 0
  while s.pos + i < n do
    let x ← unit (s.pos + i)
    if x == c '/' || x == c '\\' || x == c ';' || x == c '#' || x == c '=' then
      checkLenient
      break
    if x == c '{' || x == c '}' || x == c '[' || x == c ']' || x == c ':' || x == c ',' ||
        x == c ' ' || x == c '\t' || x == c '\x0c' || x == c '\r' || x == c '\n' then
      break
    i := i + 1
  let result := stringOfUnits s.buf s.pos (s.pos + i)
  modify fun s => { s with pos := s.pos + i }
  return result

/-- `nextName()` (after `hasNext()` returned `true` in an object). -/
def nextName : ReaderM String := do
  let p ← peekedOrPeek
  let result ←
    if p == PEEKED_UNQUOTED_NAME then nextUnquotedValue
    else if p == PEEKED_SINGLE_QUOTED_NAME then nextQuotedValue (c '\'')
    else nextQuotedValue (c '"')
  modify fun s =>
    { s with peeked := PEEKED_NONE, pathNames := s.pathNames.set! (s.pathNames.size - 1) (some result) }
  return result

/-- `nextString()` of a `STRING` or `NUMBER` token (a number as its lexeme). -/
def nextString : ReaderM String := do
  let p ← peekedOrPeek
  let result ←
    if p == PEEKED_UNQUOTED then nextUnquotedValue
    else if p == PEEKED_SINGLE_QUOTED then nextQuotedValue (c '\'')
    else if p == PEEKED_DOUBLE_QUOTED then nextQuotedValue (c '"')
    else do
      let s ← get
      set { s with pos := s.numberStart + s.numberLength }
      pure (stringOfUnits s.buf s.numberStart (s.numberStart + s.numberLength))
  modify fun s => { s with peeked := PEEKED_NONE }
  incTopIndex
  return result

/-- `nextBoolean()` (after `peek()` returned `BOOLEAN`). -/
def nextBoolean : ReaderM Bool := do
  let p ← peekedOrPeek
  modify fun s => { s with peeked := PEEKED_NONE }
  incTopIndex
  return p == PEEKED_TRUE

/-- `nextNull()` (after `peek()` returned `NULL`). -/
def nextNull : ReaderM Unit := do
  let _ ← peekedOrPeek
  modify fun s => { s with peeked := PEEKED_NONE }
  incTopIndex

/-- A reader over `text` (`new JsonReader(new StringReader(text))` with `setLenient(lenient)`): a
byte order mark at the start is skipped (`fillBuffer`). -/
def ofString (text : String) (lenient : Bool) : JsonReader :=
  let buf := utf16Units text
  if buf.size > 0 && buf.getD 0 0 == 0xFEFF then { buf, lenient, pos := 1, lineStart := 1 }
  else { buf, lenient }

end JsonReader

end Elk.Json.Gson
