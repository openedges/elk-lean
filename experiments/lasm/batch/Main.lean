/-
Lasm experiment (docs/wasm-lasm-experiment.md), Node target (`lasm build Main.lean`: wasm64 with
pthreads): lays out every model listed in LIST with `Elk.Api.layoutJson` (the settings of the C API
text function `elk_ffi_layout_json`: lenient, sorted keys, the output of `elk layout --sort-keys`)
and writes `OUTDIR/<i>.json` (or `OUTDIR/<i>.err`, the error message) for the i-th model and
`OUTDIR/report.tsv` (index, first call ms, mean ms of ITERATIONS calls after one warmup, status).
THREADS is the cap of the parallel sibling layout (`Elk.Core.Parallel.configure`, 1 = sequential).

usage: node dist/main.mjs LIST OUTDIR ITERATIONS THREADS
SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
-/
import Elk.Api
import Elk.Core.Parallel

/-- `act` and its duration in nanoseconds (monotonic clock). -/
def timeIt (act : IO α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let r ← act
  let t1 ← IO.monoNanosNow
  return (r, t1 - t0)

/-- Nanoseconds as milliseconds. -/
def ms (ns : Nat) : Float := ns.toFloat / 1e6

/-- The layout of one model, as `elk layout MODEL --sort-keys` prints it. -/
def layout (text : String) : IO (Except String String) :=
  Elk.Api.layoutJson text "" (sortKeys := true)

/-- The batch run described in the module header; exit code 2 on wrong arguments. -/
def main (args : List String) : IO UInt32 := do
  let [listFile, outDir, itersS, threadsS] := args
    | do IO.eprintln "usage: main LIST OUTDIR ITERATIONS THREADS"; return 2
  let iters := itersS.toNat?.getD 3
  let _ ← (Elk.Core.Parallel.configure (threadsS.toNat?.getD 1)).toBaseIO
  let lines ← IO.FS.lines listFile
  IO.FS.createDirAll outDir
  let mut report := "index\tfirst_ms\tmean_ms\tstatus\n"
  let mut idx := 0
  let t0 ← IO.monoNanosNow
  for path in lines do
    if path.isEmpty then continue
    let text ← IO.FS.readFile path
    let (r, firstNs) ← timeIt (layout text)
    let status ← match r with
      | .ok out => do IO.FS.writeFile s!"{outDir}/{idx}.json" out; pure "ok"
      | .error e => do IO.FS.writeFile s!"{outDir}/{idx}.err" e; pure "error"
    let mut total := 0
    if iters > 0 then
      let _ ← layout text
      for _ in [0:iters] do
        let (_, ns) ← timeIt (layout text)
        total := total + ns
    let mean := if iters > 0 then ms total / iters.toFloat else 0.0
    report := report ++ s!"{idx}\t{ms firstNs}\t{mean}\t{status}\n"
    idx := idx + 1
  let t1 ← IO.monoNanosNow
  IO.FS.writeFile s!"{outDir}/report.tsv" report
  IO.println s!"models {idx}, wall {ms (t1 - t0) / 1000.0} s"
  return 0
