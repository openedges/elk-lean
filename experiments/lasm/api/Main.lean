/-
Lasm experiment (docs/wasm-lasm-experiment.md), edge target (`lasm build Main.lean --target deno`:
single-threaded, wasm64 code on 32-bit memory, pure-JavaScript host): publishes the functions of the
npm WASM backend (plugins/org.eclipse.elk.wasm/js/elk_lean_api.js) as the program's default export.
Each function returns a promise and calls the same `Elk.Ffi` function as the C API:

- `layout_json(graph, options)`: `elk_ffi_layout_json` (the text API, `elk layout --sort-keys`)
- `layout_json_object(graph, options)`: `elk_ffi_layout_json_object` (what the npm backend's
  `layout_json` calls)
- `convert_elkt(text, flags)`: `elk_ffi_convert_elkt`
- `known_layout_algorithms()`, `known_layout_options()`, `known_layout_categories()`
- `version`: `elk_version`

A failure rejects with the message of the C API. compare/backends.mjs starts the instance the way
the generated deno/main.mjs does.
SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
-/
import Elk.Ffi
import Lasm.JS
open Lasm.JS

/-- An `Elk.Ffi` result as a JavaScript promise result: the string, or a thrown `Error`. -/
def lift (r : BaseIO (Except String String)) : Async String := do
  match ← (r.toIO : IO _) with
  | .ok s => pure s
  | .error e => throw (IO.userError e)

/-- Publishes the backend object (`Lasm.JS.exportDefault`); edge entries call it after `main`. -/
def main : IO Unit := do
  let layout ← Function.ofFn2 fun (g o : String) => lift (Elk.Ffi.layoutJson g o)
  let layoutObject ← Function.ofFn2 fun (g o : String) => lift (Elk.Ffi.layoutJsonObject g o)
  let convert ← Function.ofFn2 fun (t : String) (f : UInt32) => lift (Elk.Ffi.convertElkt t f)
  let algorithms ← Function.ofFn1 fun (_ : Data) => lift (Elk.Ffi.knownLayoutAlgorithms ())
  let options ← Function.ofFn1 fun (_ : Data) => lift (Elk.Ffi.knownLayoutOptions ())
  let categories ← Function.ofFn1 fun (_ : Data) => lift (Elk.Ffi.knownLayoutCategories ())
  exportDefault (obj [("version", toJS Elk.Ffi.version), ("layout_json", toJS layout),
    ("layout_json_object", toJS layoutObject), ("convert_elkt", toJS convert),
    ("known_layout_algorithms", toJS algorithms), ("known_layout_options", toJS options),
    ("known_layout_categories", toJS categories)])
