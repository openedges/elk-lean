import Tests.Framework
import Tests.Core.Foundation
import Tests.Core.Options
import Tests.Core.Math
import Tests.Core.Util
import Tests.Core.RustSort
import Tests.Core.JavaSort
import Tests.Core.FastFloat
import Tests.Core.Meta
import Tests.Core.Validation
import Tests.Core.Alg
import Tests.Core.Engine
import Tests.Graph.All
import Tests.Json.All
import Tests.Json.Importer
import Tests.Json.ParserFuzz
import Tests.Json.Gson
import Tests.Json.KeyMask
import Tests.Json.Overlay
import Tests.Json.Zmij
import Tests.Text.All
import Tests.AlgCommon.NetworkSimplex
import Tests.AlgCommon.Compaction
import Tests.AlgCommon.CompactionFast
import Tests.AlgCommon.Polyomino
import Tests.AlgCommon.Spore
import Tests.AlgCommon.Geometry
import Tests.AlgCommon.NodeSpacing
import Tests.Layered
import Tests.TopdownPacking
import Tests.Force
import Tests.Disco
import Tests.Spore
import Tests.VertiFlex
import Tests.Radial
import Tests.MrTree
import Tests.RectPacking
import Tests.Api.PerfBenchmark
import Tests.Api.Robustness
import Tests.Api.Sections
import Tests.Api.ConvertElkt
import Tests.Api.NodeMicroLayout
import Tests.Api.OptionDefaults
import Tests.Api.LayeredNodeJava
import Tests.Api.LayeredJavaArithmetic
import Tests.Api.LayeredP3Java
import Tests.Api.LayeredNodePromotion
import Tests.Api.RandomJava3
import Tests.Api.RandomJavaSpv
import Tests.Api.RandomJavaLm
import Tests.Api.RandomJavaGs
import Tests.Api.RandomJavaHmo
import Tests.Api.RandomJavaCov
import Tests.Api.RandomJavaExt
import Tests.Api.ElkRsJavaFixtures
import Tests.Api.MetadataJava
import Tests.Api.ParallelLayout

/-- Test driver (`lake test`). Add each plugin's `suites` here. `lake test -- --suite <prefix>` runs
only the suites whose name starts with `<prefix>`. -/
def main (args : List String) : IO UInt32 := do
  let suites :=
    Tests.Core.Foundation.suites ++ Tests.Core.Options.suites ++ Tests.Core.Math.suites ++
    Tests.Core.Util.suites ++
    Tests.Core.RustSort.suites ++ Tests.Core.JavaSort.suites ++ Tests.Core.FastFloat.suites ++ Tests.Core.Meta.suites ++ Tests.Core.Validation.suites ++
    Tests.Graph.suites ++ Tests.Json.suites ++ Tests.Json.Importer.suites ++ Tests.Json.ParserFuzz.suites ++ Tests.Json.Gson.suites ++ Tests.Json.KeyMask.suites ++ Tests.Json.Overlay.suites ++
    Tests.Json.Zmij.suites ++ Tests.Text.suites ++
    Tests.AlgCommon.NetworkSimplex.suites ++ Tests.AlgCommon.Compaction.suites ++ Tests.AlgCommon.CompactionFast.suites ++ Tests.AlgCommon.Polyomino.suites ++
    Tests.AlgCommon.Spore.suites ++ Tests.AlgCommon.Geometry.suites ++ Tests.AlgCommon.NodeSpacing.suites ++
    Tests.Layered.suites ++
    Tests.TopdownPacking.suites ++
    Tests.Force.suites ++
    Tests.Disco.suites ++
    Tests.Spore.suites ++
    Tests.VertiFlex.suites ++
    Tests.Radial.suites ++
    Tests.MrTree.suites ++
    Tests.RectPacking.suites ++
    Tests.Api.PerfBenchmark.suites ++
    Tests.Api.Robustness.suites ++
    Tests.Api.Sections.suites ++
    Tests.Api.ConvertElkt.suites ++
    Tests.Api.NodeMicroLayout.suites ++
    Tests.Api.OptionDefaults.suites ++
    Tests.Api.LayeredNodeJava.suites ++
    Tests.Api.LayeredJavaArithmetic.suites ++
    Tests.Api.LayeredP3Java.suites ++
    Tests.Api.LayeredNodePromotion.suites ++
    Tests.Api.RandomJava3.suites ++
    Tests.Api.RandomJavaSpv.suites ++
    Tests.Api.RandomJavaLm.suites ++
    Tests.Api.RandomJavaGs.suites ++
    Tests.Api.RandomJavaHmo.suites ++
    Tests.Api.RandomJavaCov.suites ++
    Tests.Api.RandomJavaExt.suites ++
    Tests.Api.ElkRsJavaFixtures.suites ++
    Tests.Api.MetadataJava.suites ++
    Tests.Api.ParallelLayout.suites ++
    Tests.Core.Alg.suites ++
    -- keep `Tests.Core.Engine` last: it registers an extra test algorithm (`core.meta.counts` expects 4)
    Tests.Core.Engine.suites
  match args with
  | ["--suite", pre] => Tests.runSuites (suites.filter (·.name.startsWith pre))
  -- the process of one `elkrs.java` case on which ELK Java does not finish
  | ["--layout-file", path] => Tests.Api.ElkRsJavaFixtures.layoutFileMain path
  -- the metadata of a fresh process (other suites register extra providers in this one)
  | ["--metadata"] => Tests.Api.MetadataJava.metadataMain
  | _ => Tests.runSuites suites
