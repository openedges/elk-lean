import Elk.Json.Parser
import Elk.Json.Gson.JsonElementTypeAdapter
import Elk.Json.ImporterState
/-!
# `org.eclipse.elk.graph.json.ElkGraphJson` (text import)

`ElkGraphJson.forGraph(String).lenient(lenient).toElk()` up to the importer: the text is read with
Gson 2.15.0 (`new JsonReader(new StringReader(graph))`, `setLenient(lenient)`, `JsonElementTypeAdapter`)
and must give a JSON object.

`readGraph` first tries the strict parser (`parseGsonFast?`), which reads every RFC 8259 document
that Gson reads into the same tree, and falls back to the Gson port (`Elk.Json.Gson`) for any other
text: Gson's extensions (comments, single quotes, unquoted names and values, `=`/`=>`, `;`, array
holes, the `)]}'` prefix, upper-case keywords, text after the value, a byte order mark), the cases where
Gson builds another tree (repeated member names, numbers of 1024 or more characters) and every
error, whose text is Gson's.
-/
namespace Elk.Json

namespace ElkGraphJson

/-- `com.google.gson.JsonIOException`, which `toElk` wraps the reader's `IOException` in. -/
def jsonIOExceptionClass : String := "com.google.gson.JsonIOException"

/-- The tree of `text` as `GSON_ELEMENT_ADAPTER.read(reader)` gives it, or the `toString()` of
the exception `toElk()` throws (`JsonIOException` around the `MalformedJsonException` or
`EOFException`). -/
def readElement (text : String) (lenient : Bool) : Except String Value :=
  match parseGsonFast? text with
  | some v => .ok v
  | none =>
    match (Gson.JsonElementTypeAdapter.read).run' (Gson.JsonReader.ofString text lenient) with
    | .ok v => .ok v
    | .error e => .error s!"{jsonIOExceptionClass}: {e.render}"

/-- `ElkGraphJson.forGraph(text).lenient(lenient).toElk()` before `JsonImporter.transform`: the graph
object, or the `toString()` of the exception Java throws (`JsonImportException: Top-level element
of the graph must be a json object.` for any other value). -/
def readGraph (text : String) (lenient : Bool := true) : Except String Value :=
  match readElement text lenient with
  | .ok v =>
    if v.isObj then .ok v
    else .error s!"{jsonImportExceptionClass}: Top-level element of the graph must be a json object."
  | .error e => .error e

end ElkGraphJson

end Elk.Json
