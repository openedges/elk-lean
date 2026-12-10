import Tests.Framework
import Elk.Api
/-!
The layout metadata against ELK Java `0.12.2` (`knownLayoutOptions()`, `knownLayoutAlgorithms()` and
`knownLayoutCategories()` of elkjs = `JsonMetaDataConverter.toJson` over `LayoutMetaDataService`).
`tests/fixtures/metadata/{options,algorithms,categories}.json` are the dumps of unmodified ELK Java
(`sh scripts/run_java_baseline.sh --metadata tests/fixtures/metadata`, `ElkMetaDump.java`); the
output of elk-lean must equal them byte for byte: option, algorithm and category order, names,
descriptions, groups, the `knownOptions` order of each algorithm (JDK 21 `HashMap` order) and the
omitted empty members.

Other suites register extra providers in the process they run in, so the metadata is produced by a
fresh process of this test driver (`elktest --metadata`, `metadataMain`) whose output the suite reads.
-/
namespace Tests.Api.MetadataJava

open Tests Elk.Api

private def fixtureDir : System.FilePath := "tests/fixtures/metadata"

/-- `elktest --metadata`: prints the three listings, one per line, separated by a line of `---`. -/
def metadataMain : IO UInt32 := do
  IO.println (← knownLayoutOptions)
  IO.println "---"
  IO.println (← knownLayoutAlgorithms)
  IO.println "---"
  IO.println (← knownLayoutCategories)
  return 0

/-- First line at which two texts differ (for the failure message). -/
private def firstDiff (a b : String) : String :=
  let la := a.splitOn "\n"
  let lb := b.splitOn "\n"
  let n := la.length.min lb.length
  let rec go (i : Nat) : String :=
    if i ≥ n then s!"lengths {a.length} vs {b.length}"
    else if la[i]! != lb[i]! then s!"line {i}"
    else go (i + 1)
  termination_by n - i
  go 0

def metadata : Suite := suite "metadata.java" do
  let app ← IO.appPath
  let out ← IO.Process.output { cmd := app.toString, args := #["--metadata"] }
  check "metadata process ends" (out.exitCode == 0)
  let parts := out.stdout.splitOn "---\n"
  checkEq "three listings" parts.length 3
  if parts.length == 3 then
    for (name, actual) in [("options", parts[0]!), ("algorithms", parts[1]!), ("categories", parts[2]!)] do
      let expected ← IO.FS.readFile (fixtureDir / s!"{name}.json")
      report s!"{name}: byte-identical to ELK Java's dump" (actual == expected)
        (firstDiff actual expected)

def suites : Array Suite := #[metadata]

end Tests.Api.MetadataJava
