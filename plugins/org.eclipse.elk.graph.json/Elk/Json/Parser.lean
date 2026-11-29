import Elk.Json.Value
/-!
# JSON parser

Strict RFC 8259 parser over the UTF-8 bytes of the input, plus a lenient mode
matching what elk-rs accepts (`preprocess_lenient_json` + the `json5` crate):
`//` and `/* */` comments, single-quoted strings, unquoted identifier keys,
trailing commas, `;` as a separator, leading `+`, `Infinity`/`NaN`, `.5`/`5.`.

Implementation: recursive descent over the UTF-8 bytes of the input string (read in place, no
`ByteArray` copy) with `USize` positions and the input byte length threaded explicitly (zero `Nat`
arithmetic per byte, `Utf8.uget`). Object member parsing is a single self-recursive loop with
inline fast paths for strict plain strings and small/non-negative integers (avoiding `PR.ok`
allocations for the vast majority of values), and object keys that are ELK member names share a
constant. Error messages and the byte positions they report are those of the previous `StateT`
parser (kept as a test reference in `tests/lean/Tests/Json/ParserReference.lean`, compared by
`Tests.Json.ParserFuzz`).
-/
namespace Elk.Json

open Elk.Core.Util

structure ParseError where
  pos : Nat
  message : String

instance : ToString ParseError := ⟨fun e => s!"{e.message} at byte {e.pos}"⟩

namespace Parser

/-- A parse result: the value and the `USize` byte position after it, or an error. -/
inductive PR (α : Type) where
  | ok (v : α) (pos : USize)
  | err (e : ParseError)

instance {α : Type} : Inhabited (PR α) := ⟨.err { pos := 0, message := "" }⟩

@[inline] private def fail {α : Type} (pos : USize) (msg : String) : PR α :=
  .err { pos := pos.toNat, message := msg }

/-! Shared persistent JSON values (immutable, so sharing is unobservable). -/

private def VAL_TRUE : Value := .bool true
private def VAL_FALSE : Value := .bool false
private def VAL_EMPTY_ARR : Value := .arr #[]
private def VAL_EMPTY_OBJ : Value := .obj #[]

/-! Byte classes (ASCII codes as `UInt8` literals: `' '` 32, `'\t'` 9, `'\n'` 10, `'\r'` 13, …). -/

@[inline] private def isDigit (x : UInt8) : Bool := x >= 48 && x <= 57

@[inline] private def isIdentStart (x : UInt8) : Bool :=
  (x >= 97 && x <= 122) || (x >= 65 && x <= 90) || x == 95 || x == 36

@[inline] private def isIdentChar (x : UInt8) : Bool := isIdentStart x || isDigit x

/-- The byte at `i`, or `0` past the end (callers test `i < n` where `0` would be ambiguous). -/
@[inline] private def byteAtU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : UInt8 :=
  if h : i < n then Utf8.uget bs i (hn ▸ h) else 0

/-- The bytes `[b, e)` of `bs` as a string. Callers pass character boundaries (positions next to
ASCII bytes), so this is the plain byte copy of `String.Pos.Raw.extract` (no UTF-8 validation:
`bs` is a valid string). -/
@[inline] private def sliceU (bs : String) (b e : USize) : String :=
  String.Pos.Raw.extract bs ⟨b.toNat⟩ ⟨e.toNat⟩

/-- Whether position `i` holds byte `c`. -/
@[inline] private def isAtU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) (c : UInt8) : Bool :=
  if h : i < n then Utf8.uget bs i (hn ▸ h) == c else false

/-! ## Whitespace and comments -/

/-- `//` comment body: up to (not including) the next `\n`. -/
private partial def skipLineCommentU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    if Utf8.uget bs i (hn ▸ h) == 10 then i else skipLineCommentU bs n hn (i + 1)
  else i

/-- `/* */` comment body: past the next `*/` (or to the end). -/
private partial def skipBlockCommentU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    if Utf8.uget bs i (hn ▸ h) == 42 && isAtU bs n hn (i + 1) 47 then i + 2
    else skipBlockCommentU bs n hn (i + 1)
  else i

/-- Inner whitespace scan loop from `i`. -/
private partial def skipBlanksLoop (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    if x > 32 then i
    else if x == 32 || x == 10 || x == 13 || x == 9 then skipBlanksLoop bs n hn (i + 1)
    else i
  else i

/-- Index of the first non-whitespace byte from `i`. Inlined `x > 32` fast path skips the loop call
completely on compact JSON. -/
@[inline] private def skipBlanksU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    if x > 32 then i
    else if x == 32 || x == 10 || x == 13 || x == 9 then skipBlanksLoop bs n hn (i + 1)
    else i
  else i

/-- Skips whitespace and comments (lenient mode), from a non-whitespace byte at `i`. -/
private partial def skipCommentsU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h1 : i + 1 < n then
    if h0 : i < n then
      if Utf8.uget bs i (hn ▸ h0) == 47 then
        let y := Utf8.uget bs (i + 1) (hn ▸ h1)
        if y == 47 then skipCommentsU bs n hn (skipBlanksU bs n hn (skipLineCommentU bs n hn (i + 2)))
        else if y == 42 then skipCommentsU bs n hn (skipBlanksU bs n hn (skipBlockCommentU bs n hn (i + 2)))
        else i
      else i
    else i
  else i

/-- Skips whitespace, and comments in lenient mode. -/
@[inline] private def skipWsU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool) (i : USize) : USize :=
  let i := skipBlanksU bs n hn i
  if lenient then skipCommentsU bs n hn i else i

/-! ## Strings -/

private def hexVal (x : UInt8) : Option Nat :=
  if isDigit x then some (x.toNat - 48)
  else if x >= 97 && x <= 102 then some (x.toNat - 87)
  else if x >= 65 && x <= 70 then some (x.toNat - 55)
  else none

/-- Four hex digits from `i`. -/
private def parseHex4U (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : PR Nat := Id.run do
  let mut v := 0
  let mut p := i
  for _ in [0:4] do
    if h : p < n then
      match hexVal (Utf8.uget bs p (hn ▸ h)) with
      | some hv =>
        v := v * 16 + hv
        p := p + 1
      | none => return fail p "invalid \\u escape"
    else return fail p "unterminated \\u escape"
  return .ok v p

private def pushChar (buf : ByteArray) (code : Nat) : ByteArray :=
  buf ++ (String.singleton (Char.ofNat code)).toUTF8

/-- Fast scan of a strict double-quoted string body from `i`: stops at `"`, `\`, a control byte
(`< 32`), or end of input. Normal characters (`>= 35` and `!= 92`) take only two comparisons. -/
private partial def scanPlainStrict (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    if x < 35 then
      if x == 34 || x < 32 then i else scanPlainStrict bs n hn (i + 1)
    else if x == 92 then i
    else scanPlainStrict bs n hn (i + 1)
  else i

/-- Fast scan of a lenient string body with closing quote `q` from `i`. -/
private partial def scanPlainLenient (bs : String) (q : UInt8) (n : USize) (hn : n = Utf8.usize bs)
    (i : USize) : USize :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    if x == q || x == 92 then i
    else scanPlainLenient bs q n hn (i + 1)
  else i

/-- The general string loop (escapes, errors) from position `i` with the decoded bytes `buf`. -/
private partial def parseStringBodyU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (q : UInt8)
    (lenient : Bool) (i : USize) (buf : ByteArray) : PR ByteArray :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    if x == q then .ok buf (i + 1)
    else if x == 92 then
      let i := i + 1
      if h2 : i < n then
        let e := Utf8.uget bs i (hn ▸ h2)
        let i := i + 1
        if e == 34 then parseStringBodyU bs n hn q lenient i (buf.push 34)
        else if e == 92 then parseStringBodyU bs n hn q lenient i (buf.push 92)
        else if e == 47 then parseStringBodyU bs n hn q lenient i (buf.push 47)
        else if e == 98 then parseStringBodyU bs n hn q lenient i (buf.push 8)
        else if e == 102 then parseStringBodyU bs n hn q lenient i (buf.push 12)
        else if e == 110 then parseStringBodyU bs n hn q lenient i (buf.push 10)
        else if e == 114 then parseStringBodyU bs n hn q lenient i (buf.push 13)
        else if e == 116 then parseStringBodyU bs n hn q lenient i (buf.push 9)
        else if e == 117 then
          match parseHex4U bs n hn i with
          | .err err => .err err
          | .ok hi i =>
            if hi >= 0xD800 && hi <= 0xDBFF then
              -- surrogate pair
              if isAtU bs n hn i 92 && isAtU bs n hn (i + 1) 117 then
                match parseHex4U bs n hn (i + 2) with
                | .err err => .err err
                | .ok lo i =>
                  if lo >= 0xDC00 && lo <= 0xDFFF then
                    parseStringBodyU bs n hn q lenient i (pushChar buf (0x10000 + ((hi - 0xD800) <<< 10) + (lo - 0xDC00)))
                  else
                    parseStringBodyU bs n hn q lenient i (pushChar (pushChar buf 0xFFFD) lo)
              else parseStringBodyU bs n hn q lenient i (pushChar buf 0xFFFD)
            else if hi >= 0xDC00 && hi <= 0xDFFF then parseStringBodyU bs n hn q lenient i (pushChar buf 0xFFFD)
            else parseStringBodyU bs n hn q lenient i (pushChar buf hi)
        else if lenient && e == 39 then parseStringBodyU bs n hn q lenient i (buf.push 39)
        else if lenient && e == 10 then parseStringBodyU bs n hn q lenient i buf   -- line continuation
        else fail i "invalid escape sequence"
      else fail i "unterminated escape"
    else if x < 32 && !lenient then fail i "control character in string"
    else parseStringBodyU bs n hn q lenient (i + 1) (buf.push x)
  else fail i "unterminated string"

/-- Whether the `len` bytes `[b, b + len)` of `bs` equal the bytes `[0, len)` of `k` (from `i`). -/
private partial def bytesEqAt (bs : String) (bn : USize) (hbn : bn = Utf8.usize bs) (b : USize)
    (k : String) (kn : USize) (hkn : kn = Utf8.usize k) (i : USize) : Bool :=
  if h2 : i < kn then
    let bi := b + i
    if h1 : bi < bn then
      if Utf8.uget bs bi (hbn ▸ h1) == Utf8.uget k i (hkn ▸ h2) then
        bytesEqAt bs bn hbn b k kn hkn (i + 1)
      else false
    else false
  else true

/-- The bytes `[b, e)` of `bs` as a string, shared with the `Elk.Json.Key` constant when it is one
of the ELK member names (later lookups then compare pointer-equal strings). -/
@[inline] private def internSliceU (bs : String) (bn : USize) (hbn : bn = Utf8.usize bs) (b e : USize) : String :=
  let len := e - b
  let j := Key.candidateIndexU bs b len
  if hj : j < 29 then
    let k := Key.all.uget j (Key.lt_all_size j hj)
    let kn := Utf8.usize k
    if kn == len && bytesEqAt bs bn hbn b k kn rfl 0 then k else sliceU bs b e
  else sliceU bs b e

/-- Parses a string literal starting at the opening quote (`"` or, lenient, `'`); `intern` shares
the `Elk.Json.Key` constants (object keys, `internSliceU`). -/
private def parseStringLitU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) (intern : Bool := false) : PR String :=
  if h : i < n then
    let q := Utf8.uget bs i (hn ▸ h)
    if q != 34 && !(q == 39 && lenient) then fail i "expected string"
    else
      let body := i + 1
      let close := if lenient then scanPlainLenient bs q n hn body else scanPlainStrict bs n hn body
      if hc : close < n then
        if Utf8.uget bs close (hn ▸ hc) == q then
          .ok (if intern then internSliceU bs n hn body close else sliceU bs body close) (close + 1)
        else
          match parseStringBodyU bs n hn q lenient body ByteArray.empty with
          | .err e => .err e
          | .ok buf j =>
            match String.fromUTF8? buf with
            | some s => .ok s j
            | none => fail j "invalid UTF-8 in string"
      else
        match parseStringBodyU bs n hn q lenient body ByteArray.empty with
        | .err e => .err e
        | .ok buf j =>
          match String.fromUTF8? buf with
          | some s => .ok s j
          | none => fail j "invalid UTF-8 in string"
  else fail i "expected string"

/-! ## Numbers -/

/-- Index of the first non-digit from `i`. -/
private partial def skipDigitsU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    if isDigit (Utf8.uget bs i (hn ▸ h)) then skipDigitsU bs n hn (i + 1) else i
  else i

/-- Value of the decimal digits `bs[i:j]` (at most 18 digits, so it fits an `i64`/`UInt64`). -/
private partial def digitsValueU64 (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i j : USize)
    (acc : UInt64) : UInt64 :=
  if i < j then
    if h : i < n then
      digitsValueU64 bs n hn (i + 1) j (acc * 10 + (Utf8.uget bs i (hn ▸ h) - 48).toUInt64)
    else acc
  else acc

/-- Whether `bs[i:]` starts with the bytes of `lit`. -/
private partial def startsWithAtU (bs : String) (bn : USize) (hbn : bn = Utf8.usize bs) (i : USize)
    (lit : String) (ln : USize) (hln : ln = Utf8.usize lit) (k : USize) : Bool :=
  if hk : k < ln then
    let bi := i + k
    if hb : bi < bn then
      Utf8.uget bs bi (hbn ▸ hb) == Utf8.uget lit k (hln ▸ hk) && startsWithAtU bs bn hbn i lit ln hln (k + 1)
    else false
  else true

/-- Value of the decimal digits `bs[i:j]` with the byte `skip` (the decimal point) left out. -/
private partial def mantissaValueU64 (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i j skip : USize)
    (acc : UInt64) : UInt64 :=
  if i < j then
    if i == skip then mantissaValueU64 bs n hn (i + 1) j skip acc
    else if h : i < n then
      mantissaValueU64 bs n hn (i + 1) j skip (acc * 10 + (Utf8.uget bs i (hn ▸ h) - 48).toUInt64)
    else acc
  else acc

/-- The double of a decimal lexeme with digits `[intStart, mantEnd)` (a decimal point at `dot`, or
`dot = mantEnd` without one), `fracDigits` digits after the point and exponent digits
`[expStart, expEnd)` (sign `expNeg`), when Clinger's fast path applies: at most 18 digits whose value
`M` is below `2^53`, and a decimal exponent `e` with `|e| ≤ 22`. Then `M` and `10^|e|` are exact
doubles and one IEEE multiplication or division (`FastFloat.ofScientificFast`) rounds the exact
decimal value correctly, which is what `strtod` returns. NaN when the fast path does not apply. -/
private def fastDecimalU (bs : String) (n : USize) (hn : n = Utf8.usize bs)
    (intStart mantEnd dot fracDigits expStart expEnd : USize) (expNeg : Bool) : Float :=
  let digits := mantEnd - intStart - (if dot < mantEnd then 1 else 0)
  if digits > 18 || expEnd - expStart > 4 then Float.nan
  else
    let m := (mantissaValueU64 bs n hn intStart mantEnd dot 0).toNat
    let ev := (digitsValueU64 bs n hn expStart expEnd 0).toNat
    let fd := fracDigits.toNat
    -- decimal exponent `±ev - fracDigits`
    if expNeg then Elk.Core.Util.FastFloat.ofScientificFast m true (ev + fd)
    else if ev >= fd then Elk.Core.Util.FastFloat.ofScientificFast m false (ev - fd)
    else Elk.Core.Util.FastFloat.ofScientificFast m true (fd - ev)

/-- `-0.0` (a top-level constant: the literal would be rebuilt by `Float.ofScientific`). -/
private def NEG_ZERO : Float := -0.0

/-- The values `.num (.int i)` for `i < 1024`, shared by every document (coordinates and sizes are
mostly small non-negative integers): the parser hands out these persistent objects instead of
allocating two cells per number (and the layout frees nothing for them). Values are immutable, so
sharing is unobservable. -/
def smallIntValues : Array Value := (Array.range 1024).map fun (i : Nat) => .num (.int (Int.ofNat i))

theorem lt_smallIntValues_size (v : USize) (h : v < 1024) : v.toNat < smallIntValues.size := by
  have h1 : v.toNat < (1024 : USize).toNat := h
  have h2 : (1024 : USize).toNat ≤ 1024 := by simp
  have h3 : smallIntValues.size = 1024 := by simp [smallIntValues]
  omega

/-- Returns the shared `smallIntValues[v]` when `v < 1024`, else `.num (.int v)`. -/
@[inline] private def smallIntVal (v : UInt64) : Value :=
  if v < 1024 then
    let u := v.toUSize
    if h : u < 1024 then smallIntValues.uget u (lt_smallIntValues_size u h) else .num (.int (Int.ofNat v.toNat))
  else .num (.int (Int.ofNat v.toNat))

/-- Returns the shared `smallIntValues[v]` for `v < 1024` using `USize`. -/
@[inline] private def smallIntU (v : USize) : Value :=
  if h : v < 1024 then smallIntValues.uget v (lt_smallIntValues_size v h) else .num (.int (Int.ofNat v.toNat))

/-- The value of a validated number lexeme `bs[start:pos]` (`neg`: leading `-`; digits
`[intStart, intStart + intDigits)`, then the fraction up to `mantEnd` with its point at `dot`, the
exponent digits `[expStart, expEnd)`), as a JSON value. -/
private def numberValueU (bs : String) (n : USize) (hn : n = Utf8.usize bs)
    (start pos : USize) (neg isFloat : Bool) (intStart intDigits mantEnd dot fracDigits expStart expEnd : USize)
    (expNeg : Bool) : PR Value :=
  -- plain integers of at most 18 digits (always within `i64`) without building the lexeme
  if !isFloat && intDigits <= 18 then
    let v := digitsValueU64 bs n hn intStart pos 0
    if !neg && v < 1024 then .ok (smallIntVal v) pos
    else if neg && v == 0 then .ok (.num (.float NEG_ZERO)) pos
    else .ok (.num (.int (if neg then -(v.toNat : Int) else (v.toNat : Int)))) pos
  else
    let f := if isFloat then fastDecimalU bs n hn intStart mantEnd dot fracDigits expStart expEnd expNeg else Float.nan
    -- `f != f` only for NaN: the fast path does not apply
    if f == f then .ok (.num (.float (if neg then -f else f))) pos
    else
      let lexeme := sliceU bs start pos
      let lexeme := if lexeme.startsWith "+" then (lexeme.drop 1).toString else lexeme
      if isFloat then .ok (.num (.float (strtodUnchecked lexeme))) pos
      else
        match parseInt64? lexeme with
        | some i => .ok (.num (.int i)) pos
        | none =>
          -- out of i64 range: parsed as u64 or f64
          let digits := if lexeme.startsWith "-" then (lexeme.drop 1).toString else lexeme
          match digits.toNat? with
          | some k =>
            if !lexeme.startsWith "-" && k <= 18446744073709551615 then .ok (.num (.int k)) pos
            else .ok (.num (.float (strtodUnchecked lexeme))) pos
          | none => fail pos "invalid number"

/-- Parses a number lexeme starting at `start` into a JSON value (`.num`). Values follow ELK Java's
JSON input (Gson numbers read with `Double.parseDouble`): floats are correctly rounded (`strtod`, or
the bit-identical fast path `fastDecimalU`), integers stay exact, and `-0` is `-0.0` (what Java
computes with). -/
private def parseNumberU (bs : String) (size : USize) (hs : size = Utf8.usize bs)
    (lenient : Bool) (start : USize) : PR Value :=
  let x0 := byteAtU bs size hs start
  let neg := x0 == 45
  -- sign
  let pos := if start < size && (neg || (x0 == 43 && lenient)) then start + 1 else start
  -- lenient Infinity / NaN
  if lenient && pos + 8 <= size && startsWithAtU bs size hs pos "Infinity" 8 rfl 0 then
    .ok (.num (.float (if neg then Float.negInf else Float.posInf))) (pos + 8)
  else if lenient && pos + 3 <= size && startsWithAtU bs size hs pos "NaN" 3 rfl 0 then
    .ok (.num (.float Float.nan)) (pos + 3)
  -- integer part (a leading zero may not be followed by more digits)
  else if isAtU bs size hs pos 48 && pos + 1 < size && isDigit (byteAtU bs size hs (pos + 1)) then
    fail pos "invalid number: leading zero"
  else
    let intStart := pos
    let intEnd := skipDigitsU bs size hs pos
    let intDigits := intEnd - intStart
    -- fraction (`dot` is the end of the integer part, the point when there is one)
    let hasDot := isAtU bs size hs intEnd 46
    if hasDot && !((intEnd + 1 < size && isDigit (byteAtU bs size hs (intEnd + 1))) || (lenient && intDigits > 0)) then
      fail intEnd "invalid number"
    else
      let mantEnd := if hasDot then skipDigitsU bs size hs (intEnd + 1) else intEnd
      let fracDigits := if hasDot then mantEnd - (intEnd + 1) else 0
      if intDigits == 0 && !hasDot then fail mantEnd "invalid number"
      else
        -- exponent
        let xe := byteAtU bs size hs mantEnd
        if mantEnd < size && (xe == 101 || xe == 69) then
          let p1 := mantEnd + 1
          let ys := byteAtU bs size hs p1
          let signed := p1 < size && (ys == 43 || ys == 45)
          let expStart := if signed then p1 + 1 else p1
          let expEnd := skipDigitsU bs size hs expStart
          if expEnd == expStart then fail expEnd "invalid exponent"
          else numberValueU bs size hs start expEnd neg true intStart intDigits mantEnd intEnd fracDigits expStart expEnd (signed && ys == 45)
        else numberValueU bs size hs start mantEnd neg hasDot intStart intDigits mantEnd intEnd fracDigits mantEnd mantEnd false

/-! ## Identifiers and literals -/

/-- Index of the first non-identifier byte from `i`. -/
private partial def skipIdentU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : USize :=
  if h : i < n then
    if isIdentChar (Utf8.uget bs i (hn ▸ h)) then skipIdentU bs n hn (i + 1) else i
  else i

/-- An unquoted (lenient) key. -/
private def parseIdentU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize) : PR String :=
  let j := skipIdentU bs n hn i
  if j == i then fail i "expected identifier"
  else .ok (sliceU bs i j) j

/-- Position after the keyword `lit` at `i` when it is not followed by an identifier character. -/
@[inline] private def matchLiteralU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (i : USize)
    (lit : String) (ln : USize) (hln : ln = Utf8.usize lit) : Option USize :=
  let j := i + ln
  if j <= n && startsWithAtU bs n hn i lit ln hln 0 then
    if hj : j < n then
      if isIdentChar (Utf8.uget bs j (hn ▸ hj)) then none else some j
    else some j
  else none

/-! ## Values -/

mutual

/-- A value starting at `i` (caller already skipped whitespace and checked `i < n` with byte `x`). -/
partial def parseValueAt (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) (x : UInt8) : PR Value :=
  if x == 123 then parseObjectU bs n hn lenient i
  else if x == 91 then parseArrayU bs n hn lenient i
  else if x == 34 then
    let body := i + 1
    let close := if lenient then scanPlainLenient bs 34 n hn body else scanPlainStrict bs n hn body
    if hc : close < n then
      if Utf8.uget bs close (hn ▸ hc) == 34 then .ok (.str (sliceU bs body close)) (close + 1)
      else
        match parseStringLitU bs n hn lenient i with
        | .ok s j => .ok (.str s) j
        | .err e => .err e
    else
      match parseStringLitU bs n hn lenient i with
      | .ok s j => .ok (.str s) j
      | .err e => .err e
  else if x == 39 && lenient then
    let body := i + 1
    let close := scanPlainLenient bs 39 n hn body
    if hc : close < n then
      if Utf8.uget bs close (hn ▸ hc) == 39 then .ok (.str (sliceU bs body close)) (close + 1)
      else
        match parseStringLitU bs n hn lenient i with
        | .ok s j => .ok (.str s) j
        | .err e => .err e
    else
      match parseStringLitU bs n hn lenient i with
      | .ok s j => .ok (.str s) j
      | .err e => .err e
  else if isDigit x || x == 45 || x == 43 || x == 46 then parseNumberU bs n hn lenient i
  else if x == 116 then
    match matchLiteralU bs n hn i "true" 4 rfl with
    | some j => .ok VAL_TRUE j
    | none => fail i "unexpected character"
  else if x == 102 then
    match matchLiteralU bs n hn i "false" 5 rfl with
    | some j => .ok VAL_FALSE j
    | none => fail i "unexpected character"
  else if x == 110 then
    match matchLiteralU bs n hn i "null" 4 rfl with
    | some j => .ok .null j
    | none => fail i "unexpected character"
  else if lenient && (x == 73 || x == 78) then parseNumberU bs n hn lenient i
  else fail i "unexpected character"

/-- A value at `i` (after optional whitespace). -/
partial def parseValueU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) : PR Value :=
  let i := skipWsU bs n hn lenient i
  if h : i < n then parseValueAt bs n hn lenient i (Utf8.uget bs i (hn ▸ h))
  else fail i "unexpected end of input"

/-- An array at `i` (the `[`). -/
partial def parseArrayU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) : PR Value :=
  let i := skipWsU bs n hn lenient (i + 1)
  if isAtU bs n hn i 93 then .ok VAL_EMPTY_ARR (i + 1)
  else parseArrayItemsU bs n hn lenient i (Array.emptyWithCapacity 4)

/-- Array elements from `i` (caller already skipped whitespace; an element is expected).
Inline fast paths for plain double-quoted strings (e.g. `sources`/`targets`) and non-negative
integers avoid `PR.ok` allocations. -/
partial def parseArrayItemsU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) (xs : Array Value) : PR Value :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    -- Fast path 1: plain strict double-quoted string (no PR allocation)
    if x == 34 && !lenient then
      let body := i + 1
      let close := scanPlainStrict bs n hn body
      if hc : close < n then
        if Utf8.uget bs close (hn ▸ hc) == 34 then
          let xs := xs.push (.str (sliceU bs body close))
          let after := skipWsU bs n hn false (close + 1)
          if ha : after < n then
            let sep := Utf8.uget bs after (hn ▸ ha)
            if sep == 44 then
              parseArrayItemsU bs n hn false (skipWsU bs n hn false (after + 1)) xs
            else if sep == 93 then .ok (.arr xs) (after + 1)
            else fail after "expected ',' or ']'"
          else fail after "unterminated array"
        else
          match parseStringLitU bs n hn false i with
          | .err e => .err e
          | .ok s j =>
            let xs := xs.push (.str s)
            let after := skipWsU bs n hn false j
            if ha : after < n then
              let sep := Utf8.uget bs after (hn ▸ ha)
              if sep == 44 then parseArrayItemsU bs n hn false (skipWsU bs n hn false (after + 1)) xs
              else if sep == 93 then .ok (.arr xs) (after + 1)
              else fail after "expected ',' or ']'"
            else fail after "unterminated array"
      else
        match parseStringLitU bs n hn false i with
        | .err e => .err e
        | .ok s j =>
          let xs := xs.push (.str s)
          let after := skipWsU bs n hn false j
          if ha : after < n then
            let sep := Utf8.uget bs after (hn ▸ ha)
            if sep == 44 then parseArrayItemsU bs n hn false (skipWsU bs n hn false (after + 1)) xs
            else if sep == 93 then .ok (.arr xs) (after + 1)
            else fail after "expected ',' or ']'"
          else fail after "unterminated array"
    else
      match parseValueAt bs n hn lenient i x with
      | .err e => .err e
      | .ok v j =>
        let xs := xs.push v
        let after := skipWsU bs n hn lenient j
        if ha : after < n then
          let sep := Utf8.uget bs after (hn ▸ ha)
          if sep == 44 || (sep == 59 && lenient) then
            let next := skipWsU bs n hn lenient (after + 1)
            if lenient && isAtU bs n hn next 93 then .ok (.arr xs) (next + 1)
            else parseArrayItemsU bs n hn lenient next xs
          else if sep == 93 then .ok (.arr xs) (after + 1)
          else fail after "expected ',' or ']'"
        else fail after "unterminated array"
  else fail i "unexpected end of input"

/-- An object at `i` (the `{`). -/
partial def parseObjectU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) : PR Value :=
  let i := skipWsU bs n hn lenient (i + 1)
  if isAtU bs n hn i 125 then .ok VAL_EMPTY_OBJ (i + 1)
  else parseObjectMembersU bs n hn lenient i (Array.emptyWithCapacity 8)

/-- Object members from `i` (caller already skipped whitespace; a key is expected).
Self-recursive single loop (compiled to `goto _start`): parses the key, `:`, inline fast-path
values (plain string, 1/2/N-digit non-negative integer) or `parseValueAt`, then `,` or `}`. -/
partial def parseObjectMembersU (bs : String) (n : USize) (hn : n = Utf8.usize bs) (lenient : Bool)
    (i : USize) (kvs : Array (String × Value)) : PR Value :=
  if h : i < n then
    let x := Utf8.uget bs i (hn ▸ h)
    -- Step 1: parse key (fast path: strict plain double-quoted key, interned)
    let keyRes : PR String :=
      if x == 34 && !lenient then
        let body := i + 1
        let close := scanPlainStrict bs n hn body
        if hc : close < n then
          if Utf8.uget bs close (hn ▸ hc) == 34 then
            .ok (internSliceU bs n hn body close) (close + 1)
          else parseStringLitU bs n hn false i true
        else parseStringLitU bs n hn false i true
      else if x == 34 || (lenient && x == 39) then
        parseStringLitU bs n hn lenient i true
      else if lenient && isIdentStart x then
        parseIdentU bs n hn i
      else fail i "expected object key"
    match keyRes with
    | .err e => .err e
    | .ok key afterKey =>
      -- Step 2: skip whitespace, expect ':'
      let colonPos := skipWsU bs n hn lenient afterKey
      if hcol : colonPos < n then
        if Utf8.uget bs colonPos (hn ▸ hcol) != 58 then fail colonPos "expected ':'"
        else
          -- Step 3: skip whitespace, parse member value
          let vi := skipWsU bs n hn lenient (colonPos + 1)
          if hv : vi < n then
            let vx := Utf8.uget bs vi (hn ▸ hv)
            -- Inline fast path A: strict plain string value
            if vx == 34 && !lenient then
              let body := vi + 1
              let close := scanPlainStrict bs n hn body
              if hc : close < n then
                if Utf8.uget bs close (hn ▸ hc) == 34 then
                  let kvs := kvs.push (key, .str (sliceU bs body close))
                  let after := skipWsU bs n hn false (close + 1)
                  if ha : after < n then
                    let sep := Utf8.uget bs after (hn ▸ ha)
                    if sep == 44 then parseObjectMembersU bs n hn false (skipWsU bs n hn false (after + 1)) kvs
                    else if sep == 125 then .ok (.obj kvs) (after + 1)
                    else fail after "expected ',' or '}'"
                  else fail after "unterminated object"
                else
                  match parseStringLitU bs n hn false vi with
                  | .err e => .err e
                  | .ok s j =>
                    let kvs := kvs.push (key, .str s)
                    let after := skipWsU bs n hn false j
                    if ha : after < n then
                      let sep := Utf8.uget bs after (hn ▸ ha)
                      if sep == 44 then parseObjectMembersU bs n hn false (skipWsU bs n hn false (after + 1)) kvs
                      else if sep == 125 then .ok (.obj kvs) (after + 1)
                      else fail after "expected ',' or '}'"
                    else fail after "unterminated object"
              else
                match parseStringLitU bs n hn false vi with
                | .err e => .err e
                | .ok s j =>
                  let kvs := kvs.push (key, .str s)
                  let after := skipWsU bs n hn false j
                  if ha : after < n then
                    let sep := Utf8.uget bs after (hn ▸ ha)
                    if sep == 44 then parseObjectMembersU bs n hn false (skipWsU bs n hn false (after + 1)) kvs
                    else if sep == 125 then .ok (.obj kvs) (after + 1)
                    else fail after "expected ',' or '}'"
                  else fail after "unterminated object"
            -- Inline fast path B: non-negative integer value (1/2/<=18 digits, zero PR alloc)
            else if vx >= 48 && vx <= 57 then
              let p1 := vi + 1
              if hp1 : p1 < n then
                let d1 := Utf8.uget bs p1 (hn ▸ hp1)
                if !isDigit d1 then
                  if d1 != 46 && d1 != 101 && d1 != 69 then
                    let kvs := kvs.push (key, smallIntU (vx - 48).toUSize)
                    let after := skipWsU bs n hn lenient p1
                    if ha : after < n then
                      let sep := Utf8.uget bs after (hn ▸ ha)
                      if sep == 44 || (sep == 59 && lenient) then
                        let next := skipWsU bs n hn lenient (after + 1)
                        if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                        else parseObjectMembersU bs n hn lenient next kvs
                      else if sep == 125 then .ok (.obj kvs) (after + 1)
                      else fail after "expected ',' or '}'"
                    else fail after "unterminated object"
                  else
                    match parseNumberU bs n hn lenient vi with
                    | .err e => .err e
                    | .ok v j =>
                      let kvs := kvs.push (key, v)
                      let after := skipWsU bs n hn lenient j
                      if ha : after < n then
                        let sep := Utf8.uget bs after (hn ▸ ha)
                        if sep == 44 || (sep == 59 && lenient) then
                          let next := skipWsU bs n hn lenient (after + 1)
                          if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                          else parseObjectMembersU bs n hn lenient next kvs
                        else if sep == 125 then .ok (.obj kvs) (after + 1)
                        else fail after "expected ',' or '}'"
                      else fail after "unterminated object"
                else if vx != 48 then
                  let p2 := vi + 2
                  if hp2 : p2 < n then
                    let d2 := Utf8.uget bs p2 (hn ▸ hp2)
                    if !isDigit d2 then
                      if d2 != 46 && d2 != 101 && d2 != 69 then
                        let kvs := kvs.push (key, smallIntU ((vx - 48).toUSize * 10 + (d1 - 48).toUSize))
                        let after := skipWsU bs n hn lenient p2
                        if ha : after < n then
                          let sep := Utf8.uget bs after (hn ▸ ha)
                          if sep == 44 || (sep == 59 && lenient) then
                            let next := skipWsU bs n hn lenient (after + 1)
                            if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                            else parseObjectMembersU bs n hn lenient next kvs
                          else if sep == 125 then .ok (.obj kvs) (after + 1)
                          else fail after "expected ',' or '}'"
                        else fail after "unterminated object"
                      else
                        match parseNumberU bs n hn lenient vi with
                        | .err e => .err e
                        | .ok v j =>
                          let kvs := kvs.push (key, v)
                          let after := skipWsU bs n hn lenient j
                          if ha : after < n then
                            let sep := Utf8.uget bs after (hn ▸ ha)
                            if sep == 44 || (sep == 59 && lenient) then
                              let next := skipWsU bs n hn lenient (after + 1)
                              if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                              else parseObjectMembersU bs n hn lenient next kvs
                            else if sep == 125 then .ok (.obj kvs) (after + 1)
                            else fail after "expected ',' or '}'"
                          else fail after "unterminated object"
                    else
                      let endPos := skipDigitsU bs n hn (vi + 3)
                      if he : endPos < n then
                        let term := Utf8.uget bs endPos (hn ▸ he)
                        if term != 46 && term != 101 && term != 69 && endPos - vi <= 18 then
                          let v := digitsValueU64 bs n hn vi endPos 0
                          let kvs := kvs.push (key, smallIntVal v)
                          let after := skipWsU bs n hn lenient endPos
                          if ha : after < n then
                            let sep := Utf8.uget bs after (hn ▸ ha)
                            if sep == 44 || (sep == 59 && lenient) then
                              let next := skipWsU bs n hn lenient (after + 1)
                              if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                              else parseObjectMembersU bs n hn lenient next kvs
                            else if sep == 125 then .ok (.obj kvs) (after + 1)
                            else fail after "expected ',' or '}'"
                          else fail after "unterminated object"
                        else
                          match parseNumberU bs n hn lenient vi with
                          | .err e => .err e
                          | .ok v j =>
                            let kvs := kvs.push (key, v)
                            let after := skipWsU bs n hn lenient j
                            if ha : after < n then
                              let sep := Utf8.uget bs after (hn ▸ ha)
                              if sep == 44 || (sep == 59 && lenient) then
                                let next := skipWsU bs n hn lenient (after + 1)
                                if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                                else parseObjectMembersU bs n hn lenient next kvs
                              else if sep == 125 then .ok (.obj kvs) (after + 1)
                              else fail after "expected ',' or '}'"
                            else fail after "unterminated object"
                      else
                        match parseNumberU bs n hn lenient vi with
                        | .err e => .err e
                        | .ok v j =>
                          let kvs := kvs.push (key, v)
                          let after := skipWsU bs n hn lenient j
                          if ha : after < n then
                            let sep := Utf8.uget bs after (hn ▸ ha)
                            if sep == 44 || (sep == 59 && lenient) then
                              let next := skipWsU bs n hn lenient (after + 1)
                              if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                              else parseObjectMembersU bs n hn lenient next kvs
                            else if sep == 125 then .ok (.obj kvs) (after + 1)
                            else fail after "expected ',' or '}'"
                          else fail after "unterminated object"
                  else
                    match parseNumberU bs n hn lenient vi with
                    | .err e => .err e
                    | .ok v j =>
                      let kvs := kvs.push (key, v)
                      let after := skipWsU bs n hn lenient j
                      if ha : after < n then
                        let sep := Utf8.uget bs after (hn ▸ ha)
                        if sep == 44 || (sep == 59 && lenient) then
                          let next := skipWsU bs n hn lenient (after + 1)
                          if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                          else parseObjectMembersU bs n hn lenient next kvs
                        else if sep == 125 then .ok (.obj kvs) (after + 1)
                        else fail after "expected ',' or '}'"
                      else fail after "unterminated object"
                else
                  -- leading zero followed by digit: `parseNumberU` produces the exact error
                  fail vi "invalid number: leading zero"
              else
                match parseNumberU bs n hn lenient vi with
                | .err e => .err e
                | .ok v j =>
                  let kvs := kvs.push (key, v)
                  let after := skipWsU bs n hn lenient j
                  if ha : after < n then
                    let sep := Utf8.uget bs after (hn ▸ ha)
                    if sep == 44 || (sep == 59 && lenient) then
                      let next := skipWsU bs n hn lenient (after + 1)
                      if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                      else parseObjectMembersU bs n hn lenient next kvs
                    else if sep == 125 then .ok (.obj kvs) (after + 1)
                    else fail after "expected ',' or '}'"
                  else fail after "unterminated object"
            -- General value (nested object, array, negative/float number, bool, null)
            else
              match parseValueAt bs n hn lenient vi vx with
              | .err e => .err e
              | .ok v j =>
                let kvs := kvs.push (key, v)
                let after := skipWsU bs n hn lenient j
                if ha : after < n then
                  let sep := Utf8.uget bs after (hn ▸ ha)
                  if sep == 44 || (sep == 59 && lenient) then
                    let next := skipWsU bs n hn lenient (after + 1)
                    if lenient && isAtU bs n hn next 125 then .ok (.obj kvs) (next + 1)
                    else parseObjectMembersU bs n hn lenient next kvs
                  else if sep == 125 then .ok (.obj kvs) (after + 1)
                  else fail after "expected ',' or '}'"
                else fail after "unterminated object"
          else fail vi "unexpected end of input"
      else fail colonPos "expected ':' but reached end of input"
  else fail i "unterminated object"

end

/-- The strict-mode value of a complete number lexeme, `none` when the lexeme is not a strict JSON
number. Used by tests. -/
def strictNumber? (lexeme : String) : Option Number :=
  let n := Utf8.usize lexeme
  if n == 0 then none
  else match parseNumberU lexeme n rfl false 0 with
    | .ok (.num num) i => if i == n then some num else none
    | _ => none

/-- Parses a complete document; trailing content (other than whitespace/comments) is an error. -/
def parseDocument (bs : String) (lenient : Bool) : PR Value :=
  let n := Utf8.usize bs
  match parseValueU bs n rfl lenient 0 with
  | .err e => .err e
  | .ok v i =>
    let i := skipWsU bs n rfl lenient i
    if i < n then fail i "trailing characters" else .ok v i

end Parser

/-- Parses a JSON document. -/
def parse (text : String) (lenient : Bool := false) : Except ParseError Value :=
  match Parser.parseDocument text lenient with
  | .ok v _ => .ok v
  | .err e => .error e

/-- `parse` with the error rendered as a string. -/
def parseString (text : String) (lenient : Bool := false) : Except String Value :=
  match parse text lenient with
  | .ok v => .ok v
  | .error e => .error (toString e)

end Elk.Json
