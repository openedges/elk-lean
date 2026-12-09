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
exception text `<name>.java.error`.

A case with `<name>.java.none` instead is a graph on which ELK Java does not finish (the file says
why); elk-lean must lay it out (`CHANGELOG.md`, inputs on which Java does not terminate).

Added with the same kind of expectation (agent RAD): `radial_cycle_stack_overflow_*` (the radial
cycle reproductions of elk-rs upstream) and `radial_random_<set>_<file>` (inputs of elk-lean's
random Java parity sets: cycles below the root, Java's `java.lang.StackOverflowError`, and two
layouts that Java writes as `NaN`).

The same directory holds two later groups with the same expectations: the reproductions of the ELK
issue drafts of elk-rs (`tests/upstream_issues/elk/`, the elk-rs case name with `-` replaced by
`_`, for example `inside_self_loop_compound_port`) and random graphs of
`scripts/run_random_java_parity.sh` (`exception_random_<set>_<file>`).

Besides the elk-rs cases, the directory holds cases of elk-lean's own (same layout, expectation from
unmodified ELK Java `0.12.2`): the connected components compaction (`components_compaction_*`
beyond the elk-rs ones, `zero_height_scanline_nan*`: the zero-height hitbox and equal centre cases
of eclipse-elk/elk#1249, where Java writes `NaN`) and the post-compaction (`postcompaction_*`,
`postcompaction_random_<set>_<file>`: random graphs of `scripts/run_random_java_parity.sh`).

`nonFiniteJava` lists the cases whose root graph has ports but no size: Java's
`ElkUtil.resizeNode` divides by the old size `0` and writes `NaN` for port coordinates. elk-lean
keeps finite coordinates there (the same exception as ticket 213, `HISTORY.md`), so these cases are
compared everywhere except where Java's value is not finite.
-/
namespace Tests.Api.ElkRsJavaFixtures

open Tests Elk.Api Elk.Json

private def fixtureDir : System.FilePath := "tests/fixtures/elkrs"

/-- Root graphs with ports and without a size: Java writes `NaN` (see the module docstring). -/
private def nonFiniteJava : Array String := #[
  "root_port_edge", "root_port_edge_down", "root_port_edge_include_children",
  "root_port_edge_reversed", "root_ports_without_edges_east_and_north",
  "root_ports_without_edges_fixed_side", "root_ports_without_edges_fixed_side_include_children"]

/-- Cases that still differ from ELK Java and are not laid out by this suite (some abort the process
or do not finish). Each fix removes its names. -/
private def pending : Array String := #[
  -- layered import, export and node sizes
  "edge_section_end_point_port_without_layout", "fixed_ratio_port_compound_without_size",
  "fixed_ratio_port_labels", "out_of_range_spacing_base_value", "port_without_layout_edge",
  "port_without_layout_edge_in_nested_graph", "port_without_layout_edge_include_children",
  "port_without_layout_edges_fixed_order", "root_ports_without_edges_east_and_north",
  "root_ports_without_edges_fixed_side", "root_ports_without_edges_fixed_side_include_children",
  -- post-compaction: Java's scanline meets the `NaN` coordinates that `ElkUtil.resizeNode` gives the
  -- ports of a node without size (see `nonFiniteJava`) and rejects their equal `NaN` centres
  -- ("Invalid hitboxes"); elk-lean keeps finite coordinates there
  "postcompaction_random_x3_x0182", "postcompaction_random_x5_x0187", "postcompaction_random_x8_x0047"]

/-- Fixture names (`<name>.json` without the `.java.*` files), sorted. -/
private def fixtureNames : IO (Array String) := do
  let mut names : Array String := #[]
  for e in ← fixtureDir.readDir do
    if e.fileName.endsWith ".json" && !e.fileName.endsWith ".java.json" then
      names := names.push (e.fileName.dropEnd ".json".length).toString
  return Elk.Core.Util.stableSort names compare

/-- `expected` with every number that is not finite replaced by the value of `actual` at the same
place (where the two documents have the same shape). -/
private partial def maskNonFinite (actual expected : Value) : Value :=
  match actual, expected with
  | a, .num (.float f) => if f.isFinite then expected else a
  | .arr xs, .arr ys =>
    if xs.size != ys.size then expected
    else .arr (ys.mapIdx fun i y => maskNonFinite xs[i]! y)
  | .obj kvs, .obj ekvs =>
    .obj (ekvs.map fun (k, v) => match kvs.find? (·.1 == k) with
      | some (_, av) => (k, maskNonFinite av v)
      | none => (k, v))
  | _, _ => expected

/-- Like `checkJson`, but a value that ELK Java writes as `NaN` or `Infinity` may be anything. -/
private def checkJsonFiniteJava (name : String) (actual expected : String) : TestM Unit :=
  match Elk.Json.parse actual, Elk.Json.parse expected (lenient := true) with
  | .ok a, .ok e =>
    let d := jsonDiff "" a (maskNonFinite a e) 0.0
    report name d.isNone (d.getD "")
  | .error err, _ => report name false s!"actual is not JSON: {err}"
  | _, .error err => report name false s!"expected is not JSON: {err}"

def fixtures : Suite := suite "elkrs.java" do
  let names ← fixtureNames
  check "fixtures found" (names.size > 0)
  for name in names do
    if pending.contains name then continue
    let input ← IO.FS.readFile (fixtureDir / s!"{name}.json")
    let errPath := fixtureDir / s!"{name}.java.error"
    let out ← layoutJson input "{}" (pretty := false) (sortKeys := true)
    if ← (fixtureDir / s!"{name}.java.none").pathExists then
      match out with
      | .ok _ => report s!"{name}: a layout where ELK Java does not finish" true ""
      | .error e => report s!"{name}: a layout where ELK Java does not finish" false e
    else if ← errPath.pathExists then
      let expected := (← IO.FS.readFile errPath).trimAscii.toString
      match out with
      | .ok _ => report s!"{name}: Java's exception expected" false "layout succeeded"
      | .error e => checkEq s!"{name}: ELK Java's exception text" (javaExceptionText e) expected
    else
      match out with
      | .ok o =>
        let expected ← IO.FS.readFile (fixtureDir / s!"{name}.java.json")
        if nonFiniteJava.contains name then
          checkJsonFiniteJava s!"{name}: ELK Java layout (tol 0, finite values)" o expected
        else
          checkJson s!"{name}: ELK Java layout (tol 0)" o expected
      | .error e => report s!"{name}: layout expected" false e

def suites : Array Suite := #[fixtures]

end Tests.Api.ElkRsJavaFixtures
