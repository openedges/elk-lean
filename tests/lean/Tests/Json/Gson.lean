import Tests.Framework
import Elk.Json
import Tests.Json.ParserFuzz
import Tests.Json.Overlay
/-!
# ELK Java's text API: Gson 2.15 reader and fast path

* `json.gson.differential`: the strict parser's fast path (`Elk.Json.parseGsonFast?`) against the
  Gson port (`Elk.Json.Gson.JsonElementTypeAdapter.read`, both strictness levels): on the parser
  seeds, random mutations of them and the corpus documents (`ELK_MODELS_DIR`, `ELK_PARSER_CORPUS`), whenever the fast path gives a tree,
  Gson gives the same tree. This is what lets `ElkGraphJson.readGraph` take the fast path.
* `json.gson.reader`: what the fast path must hand over to Gson (repeated names, nesting, long
  numbers, Gson's extensions) and a few Gson error texts.
* `json.gson.element`: `JsonElement.equals`/`hashCode` and `toString`.

The Java behaviour itself is pinned by the `gson_*` fixtures of `elkrs.java`.
-/
namespace Tests.Json.Gson

open Tests Elk.Json Elk.Core.Util

/-- Structural equality, numbers with their spelling (`Number` equality). -/
partial def treeEq : Value → Value → Bool
  | .null, .null => true
  | .bool a, .bool b => a == b
  | .num a, .num b => a == b && a.toJavaString == b.toJavaString
  | .str a, .str b => a == b
  | .arr xs, .arr ys => xs.size == ys.size && (xs.zip ys).all fun (x, y) => treeEq x y
  | .obj xs, .obj ys =>
    xs.size == ys.size && (xs.zip ys).all fun ((k1, v1), (k2, v2)) => k1 == k2 && treeEq v1 v2
  | _, _ => false

/-- The Gson tree of `text`. -/
def gsonRead (text : String) (lenient : Bool) : Except String Value :=
  match (Elk.Json.Gson.JsonElementTypeAdapter.read).run' (Elk.Json.Gson.JsonReader.ofString text lenient) with
  | .ok v => .ok v
  | .error e => .error e.render

/-- The error text of a read, or `ok <render>`. -/
def errText : Except String Value → String
  | .ok v => "ok " ++ v.render
  | .error e => e

/-- Whether the fast path, when it gives a tree for `text`, gives Gson's tree. -/
def fastAgrees (text : String) : Bool :=
  match parseGsonFast? text with
  | none => true
  | some v =>
    (match gsonRead text true with | .ok w => treeEq v w | .error _ => false) &&
    (match gsonRead text false with | .ok w => treeEq v w | .error _ => false)

def differential : Suite := suite "json.gson.differential" do
  let extra := #[
    "{\"s\":\"\\ud800\\u0041\\ud800\\ud800\\udc00\\udc00x\",\"e\":\"\\u2028\\u0000\"}",
    "[1.50, 1e2, -0, -0.0, 0.001, 0.0001, 12345678.0, 1E+0, 99999999999999999999, 9223372036854775808]",
    "{\"id\":\"root\",\"children\":[{\"id\":\"n1\",\"x\":1.5,\"labels\":[{\"text\":\"é😀\"}]}]}"]
  let mut bad : Array String := #[]
  let mut fast := 0
  for s in Tests.Json.ParserFuzz.seeds ++ extra do
    if (parseGsonFast? s).isSome then fast := fast + 1
    if !fastAgrees s then bad := bad.push s!"seed {repr s}"
  let mut r := Random.ofInt 23
  let mut count := 0
  for _ in [0:40] do
    for s in Tests.Json.ParserFuzz.seeds ++ extra do
      let (m, r') := Tests.Json.ParserFuzz.mutate s r
      r := r'
      if let some t := m then
        count := count + 1
        if (parseGsonFast? t).isSome then fast := fast + 1
        if !fastAgrees t && bad.size < 20 then bad := bad.push s!"mutation {repr t}"
  let mut files : Array String := (← Tests.Json.Overlay.corpusDocs).map (·.1)
  -- `ELK_PARSER_CORPUS=<dir>`: every `*.json` below `<dir>` as well (e.g. the Java baseline inputs)
  if let some dir ← IO.getEnv "ELK_PARSER_CORPUS" then
    for f in ← (System.FilePath.mk dir).walkDir do
      if f.extension == some "json" then files := files.push f.toString
  for f in files do
    let text ← IO.FS.readFile f
    count := count + 1
    if (parseGsonFast? text).isSome then fast := fast + 1
    if !fastAgrees text && bad.size < 20 then bad := bad.push f
  IO.println s!"json.gson.differential: {count} documents, {fast} on the fast path"
  checkEq "fast path agrees with Gson" bad #[]

def reader : Suite := suite "json.gson.reader" do
  -- the fast path hands these to Gson
  for t in #["{\"a\":1,\"a\":2}", "{\"a\":1} x", "\uFEFF{}", "{a:1}", "{\"a\":NaN}", "[1,]",
      "{\"a\":[" ++ String.ofList (List.replicate 1024 '1') ++ "]}",
      String.ofList (List.replicate 256 '[') ++ String.ofList (List.replicate 256 ']')] do
    check s!"no fast path: {(t.take 30).toString}" (parseGsonFast? t).isNone
  check "255 levels on the fast path"
    (parseGsonFast? (String.ofList (List.replicate 255 '[') ++ String.ofList (List.replicate 255 ']'))).isSome
  check "1023 digits on the fast path"
    (parseGsonFast? ("[" ++ String.ofList (List.replicate 1023 '1') ++ "]")).isSome
  -- `LinkedTreeMap.put`: the last value at the first position
  match gsonRead "{\"a\":1,\"b\":2,\"a\":{\"c\":3}}" true with
  | .ok v => checkEq "repeated name" v.render "{\"a\":{\"c\":3},\"b\":2}"
  | .error e => check s!"repeated name: {e}" false
  -- a number of 1024 characters is an unquoted string (lenient) or an error (strict)
  let long := String.ofList (List.replicate 1024 '7')
  check "long number is a string" (gsonRead ("[" ++ long ++ "]") true matches .ok (.arr #[.str _]))
  check "long number is strict error" (gsonRead ("[" ++ long ++ "]") false matches .error _)
  checkEq "nesting limit" (errText <| gsonRead (String.ofList (List.replicate 256 '[')) true)
    (("com.google.gson.stream.MalformedJsonException: Nesting limit 255 reached at line 1 column 257 path $" ++
      String.join (List.replicate 255 "[0]")))
  checkEq "end of input" (errText <| gsonRead "\n  " true)
    ("java.io.EOFException: End of input at line 2 column 3 path $")
  checkEq "unterminated object" (errText <| gsonRead "{\"id\":\"root\" \"x\":1}" true)
    (("com.google.gson.stream.MalformedJsonException: Unterminated object at line 1 column 15 path $.id\n" ++
      "See https://github.com/google/gson/blob/main/Troubleshooting.md#malformed-json"))
  checkEq "strict rejects comments" (errText <| gsonRead "// c\n{}" false)
    (("com.google.gson.stream.MalformedJsonException: Use JsonReader.setStrictness(Strictness.LENIENT) " ++
      "to accept malformed JSON at line 1 column 2 path $\n" ++
      "See https://github.com/google/gson/blob/main/Troubleshooting.md#malformed-json"))
  -- the non-execute prefix and its newline (not counted as a line)
  checkEq "prefix" (gsonRead ")]}'\n{\"a\": ?}" true |>.toOption.map (·.render)) (some "{\"a\":\"?\"}")
  checkEq "top level" (errText <| ElkGraphJson.readGraph "[]")
    ("org.eclipse.elk.graph.json.JsonImportException: Top-level element of the graph must be a json object.")

def element : Suite := suite "json.gson.element" do
  let a : Value := .obj #[("a", .num (.int 0)), ("b", .num (.float 1.5))]
  let b : Value := .obj #[("b", .num (.dec 1.5 "1.50")), ("a", .num (.dec (-0.0) "-0"))]
  check "equals ignores member order and spelling" (Elk.Json.Gson.equals a b)
  check "equal elements hash alike (0 and -0)" (Elk.Json.Gson.hashCode a == Elk.Json.Gson.hashCode b)
  -- `hashOfDoubleValue`: `Long.hashCode` of integral values, else `Double.hashCode`
  checkEq "hash 1.5" (Elk.Json.Gson.hashCode (.num (.float 1.5))) 0x3FF80000
  checkEq "hash 7" (Elk.Json.Gson.hashCode (.num (.dec 7.0 "7.0"))) 7
  checkEq "hash -1" (Elk.Json.Gson.hashCode (.num (.int (-1)))) 0
  checkEq "hash 2^63" (Elk.Json.Gson.hashCode (.num (.dec 9223372036854775808.0 "9223372036854775807"))) 0x80000000
  checkEq "toString keeps the lexeme" (Elk.Json.Gson.toJsonString b) "{\"b\":1.50,\"a\":-0}"
  checkEq "toString escapes" (Elk.Json.Gson.toJsonString (.str "a\"\\\n\x01 <")) "\"a\\\"\\\\\\n\\u0001\\u2028<\""
  checkEq "string hash" (Elk.Core.Util.String.javaHashCode "id") 3355

def suites : Array Suite := #[differential, reader, element]

end Tests.Json.Gson
