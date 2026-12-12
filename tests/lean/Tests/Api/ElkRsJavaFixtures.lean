import Tests.Framework
import Tests.JsonCompare
import Elk.Api
/-!
The Java reference cases of elk-rs (`tests/layered_java_parity/` and `tests/algorithms_java_parity/`
of elk-rs `0.12.7`, after `f74a4f87`): small graphs outside the model corpus, one for each
difference from ELK Java `0.12.2` that elk-rs fixed in December 2026 (layered option combinations,
importer and exporter corner cases, exception texts, radial, mrtree, force, fixed, disco, spore,
rectpacking, vertiflex, topdownpacking). `tests/fixtures/elkrs/<name>.json` is the input of elk-rs,
and the expectation is the result of unmodified ELK Java `0.12.2` on it
(`scripts/run_java_baseline.sh`): its layout `<name>.java.json`, compared at tolerance `0`, or its
exception text `<name>.java.error`. The `resize_zero_size_nan_*` cases come from the upstream
reproductions of elk-rs (`resize-zero-size-nan-*`).

A case with `<name>.java.none` instead is a graph on which ELK Java does not finish (the file says
why); elk-lean must not finish either (`CHANGELOG.md`, inputs on which Java does not terminate).
Each such case runs in a process of its own (this test driver with `--layout-file`, `layoutFileMain`),
which must still be laying the graph out after `NONE_MILLIS` of wall-clock time (sequentially,
`ELK_LEAN_THREADS=1`); the process then ends itself. The check cannot tell an endless loop from a
layout slower than that, but these graphs are small and lay out in milliseconds when they finish. Besides
the elk-rs Tarjan cases these are the elk-rs upstream reproductions on which Java does not finish
(`tests/upstream_issues/results.json`: the radial compaction and overlap removal, the stretch width
layerer, the Fruchterman-Reingold model with a negative iteration count, mrtree with several
parents, the node promotion after the BF model order layerer), `linear_segments_random_x1_x0041`,
`vertiflex_split_group_negative_width` and `mrtree_apportion_left_sibling_cycle` (one of 98 small
random mrtree graphs with parallel edges on which Java does not finish). The near misses of those
reproductions that Java does finish (`radial_compaction_no_termination_issue254_radial`,
`radial_compaction_no_termination_step1_radial`,
`radial_overlap_removal_no_termination_shortcut_without_child`,
`stretch_width_zero_height_node_no_edge`, `out_of_range_force_one_iteration`,
`mrtree_multiple_parents_diamond_dfs`, `model_order_layerer_label_dummy_bf_last_separate_no_label`,
and the errors `mrtree_multiple_parents_diamond`/`_fan`) have the usual expectations.

Added with the same kind of expectation (agent RAD): `radial_cycle_stack_overflow_*` (the radial
cycle reproductions of elk-rs upstream) and `radial_random_<set>_<file>` (inputs of elk-lean's
random Java parity sets: cycles below the root, Java's `java.lang.StackOverflowError`, and two
layouts that Java writes as `NaN`).

Added with the same kind of expectation (the December 2026 audit of elk-lean against ELK Java): `aud_core_kvbound*` (Java's `IllegalArgumentException` of `KVector.bound` for a port
that `LGraphUtil.createPort` places on a node with a negative width or height),
`aud_graph_tdp_*` (topdownpacking as an `ITopdownLayoutProvider`: the predicted size of a parallel
node, and Java's `UnsupportedConfigurationException` / `NullPointerException` for a child with
`HIERARCHICAL_NODE` / without a top-down node type), `aud_graph_junction_in` (input junction points,
which Java's importer clears), `aud_graph_comment_fixedgraph` (a comment node's size calculation
reads the graph's `nodeSize.fixedGraphSize`), `aud_graph_isl_yo_geom` (an inside self loop with an
input geometry is routed), `aud_graph_label_empty_placement` (a node label with an empty
`nodeLabels.placement` keeps its position) and `aud_graph_fixed_content_alignment` (no content
alignment shift for a root graph with `nodeSize.fixedGraphSize`).

The same directory holds two later groups with the same expectations: the reproductions of the ELK
issue drafts of elk-rs (`tests/upstream_issues/elk/`, the elk-rs case name with `-` replaced by
`_`, for example `inside_self_loop_compound_port`) and random graphs of
`scripts/run_random_java_parity.sh` (`exception_random_<set>_<file>`).

Besides the elk-rs cases, the directory holds cases of elk-lean's own (same layout, expectation from
unmodified ELK Java `0.12.2`): the connected components compaction (`components_compaction_*`
beyond the elk-rs ones, `zero_height_scanline_nan*`: the zero-height hitbox and equal centre cases
of eclipse-elk/elk#1249, where Java writes `NaN`), the post-compaction (`postcompaction_*`,
`postcompaction_random_<set>_<file>`: random graphs of `scripts/run_random_java_parity.sh`) and the
components placers (`components_random_<set>_<file>`: `Math.max` and the `Double.compare` order of
components with a `NaN` area), and `linear_segments_random_x1_x0041` (`.java.none`: a `NaN` node
size makes Java's linear segments balancing loop forever). The `nan_spore_*` cases beyond the elk-rs
spacing ones are the `KVector`-keyed maps of SPOrE (`sporeOverlap`, `sporeCompaction`): node centres
with a `NaN` coordinate (a compound child laid out by `fixed` whose bend point is `NaN`), infinite
centres and spacings, and centres that differ only in the sign of a zero, which Java's `HashMap`s
find by identity or `equals` and hash code (`KVectorObj`); with every cost function and both tree
constructions, the fixed root, Java's `NullPointerException` for a maximum spanning tree whose root
copy is `NaN`, and the `.java.none` centres `(∞, ∞)` that `shiftUntilUnique` cannot move apart.

The `unzip_*` cases are the layer unzipping of layered (`AlternatingLayerUnzipper`) with split values
below the option's lower bound `1`, which Java does not check: `0` (`ArithmeticException: / by
zero`, also after a `minimizeEdgeLength` heuristic that does not skip the layer), negative values
(`IndexOutOfBoundsException` for the second node of a layer, or for the insertion index of a later
new layer, or a layout when the index stays in range), `Integer.MIN_VALUE` (`OutOfMemoryError`), and
for coverage (no corpus model unzips) a few ordinary split values with and without
`resetOnLongEdges`.

The layered audit cases (`aud_inter_*`, `aud_phase_*`, same expectations): self loops
of a node with `spacing.individual` label-label, edge-edge, edge-label and node-self-loop spacings
under orthogonal, spline and polyline routing (`aud_inter_sl_indiv_*`, Java reads them per node),
the semi-interactive crossing minimisation with `-0.0` and `NaN` positions (`Double.compare`), the
post-compaction with connected comment boxes (Java's `NullPointerException`s of
`LGraphToCGraphTransformer` and `NetworkSimplexCompaction`), the stretch width layerer's `float`
average out-degree (`aud_phase_sw_float3`) and north ports with port-level `FIXED_POS` constraints and
`allowNonFlowPortsToSwitchSides` (`aud_inter_ns_port_fixedpos_allow`).

The `aud_alg_*` cases (audit of the non-layered algorithms) have the same expectations:
`aud_alg_force_underflow*` are interactive force graphs with particles at distinct positions whose
distance underflows to 0 (`x = 0` and `x = 4.9E-324`, or a subnormal `y`; the Fruchterman-Reingold
model divides by the length 0, so every Java coordinate is `NaN`; the variants reach the connected,
the non-unit priority, the 8-wide chunk and the Eades paths), `aud_alg_stress_disconnected` and
`aud_alg_stress_negative_*` (stress without separate components: unreachable nodes keep the
distance `Integer.MAX_VALUE`, negative desired edge lengths run Java's `PriorityQueue` Dijkstra) and
`aud_alg_stress_zero_edge_length` (`.java.none`: the weight `1 / (0 * 0)` is `Infinity` and the stress
`NaN`, so the default iteration limit never ends the loop).

Where Java writes `NaN` or `Infinity` (for example the port coordinates that `ElkUtil.resizeNode`
scales by `newSize / 0` on a root graph with ports and without a size), elk-lean writes `null` at
the same place; `checkJson` takes the two as equal.

The `gson_*` and `json_import_*` cases pin ELK Java's text API (`ElkGraphJson.forGraph(String)`:
Gson 2.15's lenient reading, its error texts, the `JsonImporter` accessor exceptions); their input
is the raw text (not always RFC 8259 JSON), and a file `<name>.strict` marks a case read with
`lenient(false)` (the harness's `--lenient false`).
-/
namespace Tests.Api.ElkRsJavaFixtures

open Tests Elk.Api Elk.Json

private def fixtureDir : System.FilePath := "tests/fixtures/elkrs"

/-- How long a `.java.none` case must keep laying out (milliseconds). -/
def NONE_MILLIS : UInt32 := 3000

/-- The exit code of `layoutFileMain` for a layout still running after `NONE_MILLIS`. -/
def STILL_RUNNING : UInt32 := 124

/-- The standard streams of a `.java.none` process: none. -/
private def noStdio : IO.Process.StdioConfig := { stdin := .null, stdout := .null, stderr := .null }

/-- How long the suite waits for a `.java.none` process beyond `NONE_MILLIS` before it kills it and
fails the case (milliseconds). -/
def KILL_GRACE_MILLIS : Nat := 30000

/-- `elktest --layout-file PATH`: lays out the graph of `PATH` on a thread of its own and ends the
process after at most `NONE_MILLIS`: `0` for a layout, `1` for an error, `STILL_RUNNING` when the
layout has not finished. The thread is not stopped: the process ends with `IO.Process.forceExit`
(C `_Exit`), which runs no exit handlers or static destructors while that thread still runs. -/
def layoutFileMain (path : String) : IO UInt32 := do
  let input ← IO.FS.readFile path
  let task ← IO.asTask (prio := .dedicated) (layoutJson input "{}" (pretty := false) (sortKeys := true))
  let start ← IO.monoMsNow
  while !(← IO.hasFinished task) do
    if (← IO.monoMsNow) - start >= NONE_MILLIS.toNat then
      IO.Process.forceExit STILL_RUNNING.toUInt8
    IO.sleep 20
  match task.get with
  | .ok (.ok _) => return 0
  | _ => return 1

/-- The exception text as the Java harness records it (`scripts/java/…/ElkJavaBaseline.java`:
tabs and line breaks become spaces, e.g. in Gson's `MalformedJsonException` messages). -/
def harnessText (e : String) : String :=
  String.map (fun c => if c == '\t' || c == '\n' || c == '\r' then ' ' else c) e

/-- Cases that still differ from ELK Java and are not laid out by this suite (some abort the process
or do not finish). Each fix removes its names. -/
private def pending : Array String := #[]

/-- Fixture names (`<name>.json` without the `.java.*` files), sorted. -/
private def fixtureNames : IO (Array String) := do
  let mut names : Array String := #[]
  for e in ← fixtureDir.readDir do
    if e.fileName.endsWith ".json" && !e.fileName.endsWith ".java.json" then
      names := names.push (e.fileName.dropEnd ".json".length).toString
  return Elk.Core.Util.stableSort names compare

def fixtures : Suite := suite "elkrs.java" do
  let names ← fixtureNames
  check "fixtures found" (names.size > 0)
  -- the cases on which ELK Java does not finish run in processes of their own, meanwhile the others
  let app ← IO.appPath
  let mut running : Array (String × IO.Process.Child noStdio) := #[]
  for name in names do
    if pending.contains name then continue
    if ← (fixtureDir / s!"{name}.java.none").pathExists then
      -- sequential layout: the processes run side by side with the suite and with each other
      let child ← IO.Process.spawn
        { noStdio with cmd := app.toString, args := #["--layout-file", (fixtureDir / s!"{name}.json").toString],
                       env := #[("ELK_LEAN_THREADS", some "1")] }
      running := running.push (name, child)
  check "cases where ELK Java does not finish found" (running.size > 0)
  for name in names do
    if pending.contains name then continue
    if ← (fixtureDir / s!"{name}.java.none").pathExists then continue
    let input ← IO.FS.readFile (fixtureDir / s!"{name}.json")
    let errPath := fixtureDir / s!"{name}.java.error"
    -- `<name>.strict`: Java read the text with `ElkGraphJson.forGraph(text).lenient(false)`
    let strict ← (fixtureDir / s!"{name}.strict").pathExists
    let out ← layoutJson input "{}" (lenient := !strict) (pretty := false) (sortKeys := true)
    if ← errPath.pathExists then
      let expected := (← IO.FS.readFile errPath).trimAscii.toString
      match out with
      | .ok _ => report s!"{name}: Java's exception expected" false "layout succeeded"
      | .error e => checkEq s!"{name}: ELK Java's exception text" (harnessText (javaExceptionText e)) expected
    else
      match out with
      | .ok o =>
        let expected ← IO.FS.readFile (fixtureDir / s!"{name}.java.json")
        checkJson s!"{name}: ELK Java layout (tol 0)" o expected
      | .error e => report s!"{name}: layout expected" false e
  -- every process ends itself after `NONE_MILLIS`; one that does not is killed and fails its case
  let deadline := (← IO.monoMsNow) + NONE_MILLIS.toNat + KILL_GRACE_MILLIS
  for (name, child) in running do
    let mut code : Option UInt32 := none
    repeat
      code ← child.tryWait
      if code.isSome || (← IO.monoMsNow) >= deadline then break
      IO.sleep 20
    match code with
    | some exitCode =>
      report s!"{name}: no result within {NONE_MILLIS} ms, like ELK Java (does not finish)"
        (exitCode == STILL_RUNNING) s!"exit code {exitCode} (0: layout, 1: error)"
    | none =>
      child.kill
      discard child.wait
      report s!"{name}: no result within {NONE_MILLIS} ms, like ELK Java (does not finish)" false
        s!"the process did not end itself within {NONE_MILLIS + KILL_GRACE_MILLIS.toUInt32} ms and was killed"

def suites : Array Suite := #[fixtures]

end Tests.Api.ElkRsJavaFixtures
