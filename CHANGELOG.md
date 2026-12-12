# Changelog

All notable changes to elk-lean are documented here. The format follows
[Keep a Changelog](https://keepachangelog.com/en/1.1.0/); versions are aligned
with the ELK release they port (see `VERSIONING.md`).

## [Unreleased]

### Changed
- **Option values are parsed like ELK Java's `LayoutOptionData.parseValue`** (and elkjs, which is
  compiled from it); before, elk-lean accepted more spellings, like elk-rs:
  - An enum value is the exact Java constant name or an ordinal (`Integer.parseInt`): `"DOWN"`,
    `"3"`. Other spellings (`"down"`, `"multiEdge"`, `"LEFT_UP"`, `" DOWN"`) are ignored like in ELK
    Java; the JSON importer no longer has its own lenient case for `elk.direction`.
  - An enum set (`"[A, B]"`) splits on `[`, `]`, `,` and white space like Java's
    `enumSetForStringArray`; one unknown component drops the whole value.
  - Numbers in option values, `KVector`/`KVectorChain`/padding/margin strings and string
    coordinates in JSON use Java `Double.parseDouble` (`1d`, `0x1p3`, `Infinity`, surrounding
    control characters trimmed; `inf` and `nan` are no numbers) and `Integer.parseInt` (Unicode
    decimal digits such as `٣`).
  - Booleans use Java `equalsIgnoreCase` (`"falſe"` is `false`).
  - A JSON number given as an option value is read from the string Gson hands to ELK Java
    (`Double.toString` form for non-integers): an INT option of `2.0` or `1e2` is ignored like in
    Java, and `1e400` is `Infinity` for a double option.
- **Non-finite results follow ELK Java**: node sizing, layered geometry, the components placers and
  the components compaction use Java's `Math.min`/`Math.max` (a `NaN` operand gives `NaN`) where
  they used `f64::min`/`max` (which skips `NaN`), `ElkMath.maxd` where Java calls it, and
  `Double.compare` to sort component areas; `createExternalPortDummy` divides `FIXED_RATIO`
  positions by a zero size like Java. Where ELK Java's layout has non-finite numbers, elk-lean's
  now has them in the same places on the model corpus and the random graph sets (written as
  `null`). This includes
  `tickets/layered/213_componentsCompaction.elkt`, which kept a finite result before (0.12.0
  "Deliberate choices"), and `ElkUtil.resizeNode`/`LGraphUtil.resizeNode` on a node of size `0`:
  like Java they scale its port coordinates by `newSize / 0`, so the ports get `NaN`/`±Infinity`
  coordinates (elk-lean kept them before). Every other `Float` maximum and minimum with a Java
  counterpart was checked against its Java line (core, JSON import, compaction, mrtree,
  rectpacking, spore, DisCo, VertiFlex, top-down packing, force; the JSON output corrections that
  elk-lean took over from elk-rs have no Java line and keep their rules): Java's `Math.max`/`min`, comparison chains, `DoubleStream`
  folds (`NoSuchElementException` without elements) and `Double.compare` orders, and no more
  fallbacks of elk-lean's own, such as `ElkUtil.computeChildAreaDimensions` and the longest path
  compaction replacing a non-finite result by `0`. The JSON importer keeps non-finite edge section
  and bend point coordinates (only shape coordinates are sanitised, like Java), and the
  `CompareFuzzy` comparisons of the compaction are Guava's `fuzzyCompare`/`fuzzyEquals`. SPOrE
  (`sporeOverlap`, `sporeCompaction`) finds its vertices like Java's `HashMap<KVector, …>`: by
  object identity or `equals`, so a vertex with a `NaN` coordinate is found only as itself and
  `-0.0`/`0.0` are different keys; it throws Java's `NullPointerException`s for a `NaN` root of the
  maximum spanning tree and for `MINIMUM_ROOT_DISTANCE` without a known root, and two vertices at
  the same infinite position do not terminate, like Java. The
  phase-trace comparison (`scripts/compare_phase_traces.py`) takes the same non-finite value on
  both sides as equal, like the model comparison.
- **Inputs on which ELK Java does not terminate do not terminate in elk-lean either** (this reverses
  the 0.12.0 "Deliberate choices" entry; elk-rs throws an `UnsupportedGraphException` there instead).
  The loops that elk-lean ended or replaced by an exception now run like Java's: the SCC cycle
  breakers (`SCConnectivity`, `SCCNodeTypeCycleBreaker`) repeat a round without an edge to reverse,
  the linear segments balancing keeps going on a `NaN` deflection, the radial overlap removal keeps
  expanding a ring whose overlapping nodes never separate (no fixed-point or "never separates"
  stop), the Fruchterman-Reingold model with a negative `force.iterations`, VertiFlex
  `RelativeXPlacer.splitGroup` with a negative `desiredLeft`, and mrtree `NodePlacer.apportion` on a
  cyclic left sibling chain (it threw `java.lang.StackOverflowError` before). Errors that Java
  reaches for sure (`StackOverflowError`, `OutOfMemoryError` of the layerers and radial walks) are
  still thrown at once. `tests/fixtures/elkrs/` holds 20 such inputs (`<name>.java.none`); the test
  driver runs each in a process of its own and requires that it is still running after 3 s. Java
  orders the later radial rings by identity hash (`HashSet`), which elk-lean does not reproduce, so
  a ring that ends in some Java runs can be endless in elk-lean, and the other way round (no such
  case in the random graph sets).

- **JSON text is read like ELK Java's text API** `ElkGraphJson.forGraph(String).toElk()` (CLI
  `elk layout`/`elk batch`, the C API text functions, Lean `layoutJson`). The reader is a port of
  Gson 2.15.0 (the version ELK 0.12.2's `[2.7.0,)` range resolves to), lenient by default like
  Java: comments, unquoted names and values, single quotes, `=`/`=>`, `;`, array holes, the `)]}'`
  prefix, text after the value ignored, a repeated name replacing the earlier value, at most 255
  nested arrays and objects, an unquoted `NaN` read as a string. Errors are Java's texts
  (`com.google.gson.JsonIOException: …MalformedJsonException: … at line L column C path P`,
  Gson's accessor exceptions such as `UnsupportedOperationException` for a missing or `null`
  coordinate, `value already present` for equal node objects, `JsonImportException: Top-level
  element of the graph must be a json object.`). Valid RFC 8259 JSON still takes the fast parser;
  the output format is unchanged. `elk layout --strict` reads like `lenient(false)` (Gson's
  `LEGACY_STRICT`). The json5 lenient mode taken over from elk-rs is removed (trailing commas,
  `+1`, `.5` and the like are now read the way Gson reads them). npm `layout(graph)`, the `.elkt`
  path and the WASM backend pass the graph object and are unchanged.
- **Layout metadata is ELK Java's**: the layered option ids are Java's `org.eclipse.elk.layered.*`
  (they were `org.eclipse.elk.alg.layered.*`, from elk-rs); keys under the old ids are ignored like
  any unknown key in ELK Java (the one legacy id is `org.eclipse.elk.layered.northOrSouthPort`).
  `knownLayoutOptions()`, `knownLayoutAlgorithms()`, `knownLayoutCategories()` and
  `elk options|algorithms|categories` are byte-identical to Java's `JsonMetaDataConverter`
  output: Java's registration order, names, descriptions and groups, the algorithms' `knownOptions`
  in JDK `HashMap` order, empty `category`/`supportedFeatures`/`knownLayouters` omitted, the
  algorithm ranks of Java (topdownpacking before vertiflex), `box.packingMode` registered once by
  the core options and `org.eclipse.elk.mrtree.graphProperties` no longer registered.

### Added
- `elk layout --strict` (Gson `LEGACY_STRICT`; lenient stays the default, like ELK Java).
- C API `elk_lean_layout_json_object` and `elk_lean_layout_json_object_threads`: the graph as
  JSON object text the way elkjs receives it (RFC 8259, no nesting limit); the NAPI addon's and the
  WASM backend's `layout` use them.
- `scripts/run_java_baseline.sh --metadata` (ELK Java's metadata dump), the metadata fixtures in
  `tests/fixtures/metadata/` and the test suite `metadata.java`; the Java reference fixtures in
  `tests/fixtures/elkrs/` grow to 582 (349 layouts, 212 exceptions, 21 inputs on which Java does not
  finish; `.strict` marks the 26 cases read with `lenient(false)`).

### Fixed
- **Layered (`#1`)**: `OrthogonalSelfLoopRouter` no longer drops bend points when only
  `insideSelfLoops.yo` is set without `insideSelfLoops.activate` (matching ELK Java).
- **Layered (`#2`)**:
  - `LongEdgeJoiner` reads live `incomingEdges`/`outgoingEdges` heads on each iteration instead of
    iterating over stale snapshots.
  - `NetworkSimplexPlacer.isFlexibleNode` reads `SPACING_PORTS_SURROUNDING` directly from the node
    and matches Java's `(0 - 1) * portSpacing` on empty sides.
  - `PortPlacement`, `NorthSouthPortPreprocessor`, `SortByInputModelProcessor`, and
    `AbstractBarycenterPortDistributor` only refresh `cachePortSides` when port sides are already
    cached.
- **Core & algorithms (`#3`)**:
  - `BoxLayoutProvider` uses a Java `PriorityQueue` binary min-heap (`Float.compareJava`) in
    `mergeAndPlaceMixed` and applies `Float.toF32` to `objSpacing`.
  - `LayoutOptionData` trims ASCII whitespace when parsing `.double` option values.
  - `ElkUtil` uses Java `Math.signum` (`signum(±0.0) = ±0.0`) and matches Java floating-point sum
    grouping in `resizeNode`; aligned floating-point sum/difference grouping order in
    `ComponentsCompactor`, `FinalSplineBendpointsCalculator`, `Radial.CalculateGraphSize`,
    `Spore.ElkGraphImporter`, and `RandomLayoutProvider`.
- **JSON & ELK Text (`#4`)**:
  - `Json.Exporter` matches Java `JsonExporter.getShortOptionKey` (shortest unambiguous suffix) and
    formats `double`, `KVector`, `KVectorChain`, `doubleList`, and `ElkSpacingProperties` option
    strings with `Float.toJavaString`.
  - `Json.Importer` populates both sides of `incomingSections`/`outgoingSections` without
    duplicates, and `Json.TransferOverlay` normalizes root `-0.0` via `+ 0.0` to match Java.
  - `Text.Loader` preserves first-assignment-wins semantics on duplicate `.elkt` properties (while
    keeping declaration order of distinct keys).
- **Helper functions (`#5`)**:
  - `ElkGraphUtil.allIncidentEdgesForShape` follows Java's `allIncidentEdges(ElkConnectableShape)`
    (incoming edges first, no port edges for a node). This changes the order of `junctionPoints`
    of the `fixed` algorithm with orthogonal routing when a port has incoming and outgoing edges.
  - `ElkGraphUtil.containingGraph` of a port (and of a port label) is the graph of the port's
    node.
  - `Math.toRadians`/`toDegrees` multiply by JDK's `DEGREES_TO_RADIANS`/`RADIANS_TO_DEGREES`.
  - `ElkMath.powd`/`powf` keep Java's `int` overflow of `-Integer.MIN_VALUE` (`powd(0, MIN_VALUE)`
    is `1.0`).
  - Guava `DoubleMath.fuzzyEquals`/`fuzzyCompare` (equal infinities, NaN) in `ElkMath`,
    `RadialUtil`, `ElkSpacings`, and `LayeredSpacings`.
  - `ElkPadding.parse`, `ElkMargin.parse`, and padding/margin option values use one port of Java
    `Spacing.parse` (delimiters only at the ends, exactly one `key=value` per token, unknown keys
    ignored, `[]` is all `0`).
  - `ElkRectangle` equality is Java `Double.equals` per field.
  - `CubicSplineInterpolator` adds with Java `KVector.sum` (from `(0.0, 0.0)`, so no `-0.0`).
  - `Float.toJavaString` prints subnormals like JDK 19+ `Double.toString` (`4.9E-324`).
  - `String.jtrim`/`isBlank` (and `double` option values) trim every character up to U+0020 like
    Java `String.trim`.
  - `ElkUtil.toSafePathName` treats only ASCII white space as Java regex `\s`.
  - The lower bound of `nodePlacement.linearSegments.deflectionDampening` is exclusive.
- **Follow-ups to `#5`**:
  - `LPort.getAbsoluteAnchor` and the other ports of Java `KVector.sum` (`SplineEdgeRouter`,
    `ElkGraphLayoutTransferrer`, `EndLabelPreprocessor`) add onto `(0.0, 0.0)`, so an anchor of
    `-0.0` parts is `+0.0`.
  - `ElkUtil.determineJunctionPoints` takes the first section of every other edge at the port
    whatever their count, and its errors are Java's (`IllegalArgumentException` for an edge
    without exactly one section, EMF's `BasicIndexOutOfBoundsException` for another edge without
    sections).
  - `KVector.parse` drops trailing empty tokens like Java `String.split` (`"(1,2,)"` is `(1, 2)`).
- **JSON output (from elk-rs `4a2044ef`)**: the adjustments of the JSON output after the layout
  (compaction of a passthrough node, inside self loops, fixed-order port surroundings) read their
  options like the option setter: under any key it takes (`elk.hierarchyHandling` as well as
  `org.eclipse.elk.hierarchyHandling` and `hierarchyHandling`), an enum given as its ordinal, and
  the last value that parses. A passthrough node of a graph with `"elk.hierarchyHandling": 1` or
  `"elk.hierarchyHandling": "INCLUDE_CHILDREN"` keeps the width 24 like in ELK Java (it was
  compacted to 4). With global options the importer applies the keys of an element in the order
  of their names (unchanged, from elk-rs; ELK Java applies them in the order of the text), and the
  adjustments read them in that order too, so they see the value the layout used.
- **ELK Java results for the Java reference cases of elk-rs** (December 2026): the 220 cases of
  elk-rs 0.12.7 and 174 more (from elk-rs' register of upstream defects and its upstream
  reproductions, elk-lean's random graphs, compaction cases and its audit of non-finite values) in
  `tests/fixtures/elkrs/`, each
  compared with unmodified ELK Java 0.12.2:
  - **Layered cycle breaking**: `Tarjan` tests a component root on two boxed `Integer` objects
    like Java (`==` is true only in `[-128, 127]`), so the SCC cycle breakers reverse the same
    edges as Java from the 129th node of a search on. Where Java then repeats a round forever
    (components but no edge to reverse), so does elk-lean.
  - **Radial**: a cycle below the root ends the layout with Java's
    `java.lang.StackOverflowError` instead of overflowing the native stack; the tree walks are
    iterative, so trees deeper than Java's thread stack are laid out. The overlap removal has no
    pass limit, like Java (where an overlapping pair never separates, neither finishes).
  - **Exceptions**: Java's exception class and text where Java fails — model order layerers with
    label dummies (`NoSuchElementException`, `NullPointerException`), the model order node
    comparator, interactive external ports with incoming and outgoing edges, network simplex
    node placement with self-loop ports, port sides `UNDEFINED` in self loops, inside self loops
    of compound ports (`ConcurrentModificationException`), the interactive, min-width and
    stretch-width layerers on partition cycles (`OutOfMemoryError` at the states where Java
    cannot finish), topdown layout without a node type or with paddings larger than the size the
    parent parallel node gives (Java appends the node's identifier) and the JSON importer's texts
    and check order.
  - **Components compaction**: the layered copies of Java's scanline and longest-path algorithms
    (event order for zero-height hitboxes, `TreeSet` semantics, group lock flags that carry into
    the next pass), placeholders before extension nodes, and a single component is compacted
    as well. An explicit `edgeRouting: UNDEFINED` no longer favours straight edges, and
    post-compaction with polyline routing throws Java's
    `Compaction not supported for POLYLINE edges.`
  - **Layered import**: `spacing.base` is applied; edgeless ports of a root graph with side-fixed
    port constraints are no external ports (an elk-rs rule); an edge end at a `NO_LAYOUT` port
    gets a new port of the port's node, like Java. `RectangleStripOverlapRemover` keeps Java's
    `TreeSet` rule and `HierarchicalPortConstraintProcessor` sorts with Java's comparator.

- **Remaining elk-rs rules replaced by ELK Java's** (December 2026; each case is compared with
  unmodified ELK Java 0.12.2 in `tests/fixtures/elkrs/`):
  - **Layer unzipping**: `layerUnzipping.layerSplit` values below the option's lower bound `1`,
    which Java does not check, behave like Java: `0` throws `java.lang.ArithmeticException: / by
    zero`; negative values use Java's `int` remainder and `int` insertion offsets (Java's
    `IndexOutOfBoundsException` texts where an index leaves the list, Java's layout where it stays
    inside); `Integer.MIN_VALUE` throws `java.lang.OutOfMemoryError: Java heap space`. Before,
    elk-lean skipped such layers like elk-rs.
  - **Layered crossing minimisation**: port ranks are computed in `float` operation by operation
    like Java (elk-rs rounds only when storing, so already the second input port of a node got a
    rank one `float` step away); the semi-interactive crossing minimiser orders positions with
    `Double.compare` and sets its constraint flag like Java.
  - **Layered self loops and post-compaction**: the self-loop spacings are read per node
    (`spacing.individual`); post-compaction with connected comment boxes throws Java's
    `NullPointerException`s; the stretch width layerer averages the out-degree in `float`;
    north/south ports may switch sides whenever the port sets `allowNonFlowPortsToSwitchSides`.
  - **Layered import and export**: input `junctionPoints` are cleared; comment boxes are sized with
    the graph's options; inside self loops with an input route are routed again; a node label with
    an empty `nodeLabels.placement` keeps its position; a `nodeSize.fixedGraphSize` root graph gets
    no content-alignment shift; an edge end on a node with a negative width or height throws Java's
    `IllegalArgumentException` (`KVector.bound`) instead of clamping.
  - **Top-down layout**: topdownpacking predicts a parallel node's size like Java; a hierarchical
    or untyped child laid out by topdownpacking gets Java's exception; a hierarchical node keeps the
    size its algorithm gives it, also with `nodeSize.fixedGraphSize`.
  - **Force, stress, rectpacking**: a particle pair whose distance underflows to `0` divides by `0`
    like Java (non-finite coordinates); stress keeps Java's `Integer.MAX_VALUE` distance for
    unreachable nodes, weights `1/(d*d)` without a guard (a zero desired edge length never
    finishes, as in Java) and runs Java's `PriorityQueue` Dijkstra for negative edge lengths;
    rectpacking throws Java's `IndexOutOfBoundsException` for the last row or block of an empty
    list.
- **WASM memory limit in the npm README and its gate test**: since the orthogonal router packs its
  dependency table, the 4 GB WASM build lays out a layered node with up to 10,500 ports, each to its
  own target node (11,000 run out of memory; the README said 8,000). The large-memory test
  (`ELK_LEAN_TEST_LARGE_MEMORY=1`) expected 10,000 ports to fail and failed itself; its
  out-of-memory graph now has 20,000 ports.

### Performance
- **Network simplex (elk-rs issue #6, from elk-rs `171d7b98`)**: after each pivot, ELK Java numbers
  the whole spanning tree again, computes every cut value again and scans every edge for the
  entering edge. With integral weights and a spanning tree, `NetworkSimplex` (layering, node
  placement, compaction) now makes the same pivots with the bookkeeping of Graphviz `ns.c`: cut
  values change on the cycle of the entering edge, postorder numbers in the subtree of its top
  node, the entering edge is searched in the smaller component with Java's tie rule, and the
  leaving edge is the first negative tree edge in Java's order. The feasible tree walks only from
  the new tight edge when it is the only one. The output is unchanged; the network simplex of the
  graph in elk-rs issue #6 (27,596 auxiliary nodes) takes 18 s instead of 292 s.

### Known differences
- A lone surrogate escape in a JSON string (`"\uD800"` without its pair) becomes U+FFFD: Lean
  strings hold Unicode scalar values only, so two such strings that differ in Java compare equal
  in elk-lean (ELK Java lays such a graph out; writing its result as UTF-8 then fails).
- Unchanged from 0.12.0 ("Java run context"): the order of Java's `HashSet`s keyed by identity hash
  codes, such as radial's next-level sets, differs between Java runs and is not reproducible; the
  `StackOverflowError` depth of mrtree on very deep trees depends on the JVM's stack.

## [0.12.2] - 2026-11-30

Aligned with upstream **Eclipse Layout Kernel 0.12.2** (`external/elk` `cd287dc2`, Maven Central
`org.eclipse.elk:*:0.12.2`) and **elkjs 0.12.2** (`external/elkjs` `4ef2a1de`), porting all 18
upstream fixes, `InteractiveLayeredGraphVisitor`, and 15 new Java test suites with zero-allocation
hot-path tuning and 64-byte `LGraphArena` preservation.

### Upstream 0.12.2 alignment
- **Core (`eclipse-elk/elk#1232`)**: `RecursiveGraphLayoutEngine.postProcessInsideSelfLoops` now
  also offsets inside self-loop edge labels by `(xOffset, yOffset)`.
- **SPOrE (`#1242`, `#1244`, `#1247`)**:
  - `ScanlineOverlapCheck.insert` removes the premature `overlapsFound` break and stops only once
    `other.rect.x >= node.rect.x + node.rect.width` (within fuzziness).
  - `SporeOverlapRemovalOptions`, `SporeCompactionOptions`, and `SporeMetaDataProvider` now register
    `org.eclipse.elk.randomSeed` support with default `1`.
  - `Spore.ElkGraphImporter` persists its seeded `JavaRandom` across `importGraph` and `updateGraph`
    and uses `shiftUntilUnique` to separate colliding centers in both phases (resolving zero-size
    scanline hitbox failures).
- **RectPacking (`#1215`, `#1237`, `#1239`)**:
  - `InteractiveNodeReorderer` replaces the inconsistent equal-position comparator with a consistent
    reverse model-order tie-breaker.
  - `AreaApproximation.findBestCandidate` handles `candidates.size >= 2` tied candidates (fixing
    zero-size rectangles with zero spacing).
  - `Compaction.placeBeside` updates `nextBlock.parentRow := row` when moving a block from the next
    row.
- **Layered (`#1210`, `#1216`, `#1217`, `#1219`, `#1221`, `#1223`, `#1225`, `#1227`, `#1229`,
  `#1230`, `#1234`, `#1241`, `#1245`)**:
  - **New**: full port of `Elk.Alg.Layered.InteractiveLayeredGraphVisitor` (including `#1221`
    `removeConstraintToOtherLayer`, Java `+=` RHS floating-point grouping, and exact
    `java.lang.IndexOutOfBoundsException` on negative `POSITION_CHOICE_CONSTRAINT`).
  - `LayeredMetaDataProvider`: `layering.layerId` and `crossingMinimization.positionId` visibility
    changed to `VISIBLE` with updated upstream descriptions (`#1234`).
  - `CompoundGraphPreprocessor`: guards `PORT_CONSTRAINTS := FIXED_SIDE` with `!isSideFixed`,
    passes actual node size and port positions to `createExternalPortDummy` in hierarchy edges and
    inside self-loops, and avoids downgrading `PORT_CONSTRAINTS` (`#1230`).
  - `ElkGraphImporter`: rejects model-order strategies in nested `INCLUDE_CHILDREN` graphs with
    ELK Java's exact `UnsupportedConfigurationException` (`#1241`).
  - `BreadthFirstModelOrderLayerer` & `DepthFirstModelOrderLayerer`: added zero-allocation
    `checkEdgesPointToLaterLayers` throwing ELK Java's exact `UnsupportedGraphException` with origin
    node designations (`#1219`).
  - `GraphStats`, `ARDCutIndexHeuristic`, `MSDCutIndexHeuristic`, `BreakingPointInserter`: always
    apply default cut legality before `WRAPPING_VALIDIFY_FORBIDDEN_INDICES` (`#1223`), forbid cuts
    adjacent to label-dummy layers, scan nearest legal unused cut in ARD, guard MSD/multi-edge cuts,
    and remove label-adjacent cuts (`#1245`).
  - `SelfLoopPortRestorer` (`>= 0` net-flow split, `#1227`), `LabelPlacer` (`rightmostPort` in
    four-sided loops, `#1225`), `LayerSweepCrossingMinimizer` (`portInfluence != 0`, `#1210`), and
    verified deterministic insertion order in `EndLabelSorter` (`#1216`, `#1217`) and
    `SplineEdgeRouter`/`SplineSegment` (`#1229`).
- **Tooling & references**: `scripts/bump_version.py` now also tracks `Elk.Api.elkVersion`,
  `lakefile.lean` header/description, `scripts/java/pom.xml`, and
  `plugins/org.eclipse.elk.live/{src/app/chrome.ts,index.html}`; `.github/scripts/place_artifacts.sh`
  ships `plugins/org.eclipse.elk.js/NOTICE` (explicitly no GMP/LGPL) in all 5 CI-published platform
  packages; `testEntryPoints.test.mjs` invokes `loadNativeAddon()` so WASM-vs-NAPI parity assertions
  execute; `elk-lean-live` scripts/tests support Windows `.exe` defaults and prerelease badge versions;
  `elk-rs` pin updated to `be2f0770` (ELK 0.12.2).

### Performance & optimization
- Zero-allocation arena scans for `#1219` `checkEdgesPointToLaterLayers` and single-pass
  `GraphStats.initBothCutsAllowedPure`.
- Kept `LGraphArena` at 7 fields (64 bytes, 1 cache line) by deriving `#1219` target designations on
  the error path in `LayeredLayoutProvider.findNonForwardTarget`.
- Same-session Apple M1 interleaved benchmarks vs `elk-rs` (`be2f0770`) `rust_api` (official
  baselines refreshed in `tests/perf/` and `tests/perf/release/`): release CLI (ThinLTO + full PGO +
  Fast TLS, no GMP) synthetic 26 geomean **0.44x** (**0.56x** vs `rust_native`, all 26 faster than
  `rust_native`), 1,447-model corpus sequential **0.70x** (`2,691.5 ms` vs `3,844.6 ms`, **1,447 /
  1,447 faster than `rust_api`**, max `0.99x`, per-model geomean `0.64x`), parallel `--threads 8`
  **0.59x** (`2,257.1 ms`, `1.19x` speedup over sequential); development CLI synthetic **0.52x**,
  corpus **0.84x** (`3,233.0 ms` vs `3,844.6 ms`, per-model geomean `0.79x`); RSS flat over 50 vs
  500 iterations (`18.00→18.02 MB` dev, `16.22→16.20 MB` release).

### Verification status
- `lake build`: 0 warnings, 0 errors; forbidden patterns 0. `lake test`: **17,789 passed, 0 failed**
  (+311 new tests, 5 env-gated skips: `core.javaSinCos.large`, `core.util.JavaSort.full`,
  `core.util.JavaSort.bench`, `layered.p4nodes.bk.oracleReplay`, `spv.javaAsin`).
- **ELK Java 0.12.2 corpus parity**: **1,996 / 1,997 exact (tol 0)** (only ticket 213's intentional
  NaN exception drifts; forward vs reverse geometry variance **0 / 1,997**); layered phase-step
  traces **1,823 / 1,997** exact (0 new drifts); ELK Text loader **897 / 897**, end-to-end
  **894 / 897**.
- **Parallel 3-mode & release CLI byte identity**: **1,997 / 1,997** byte-identical.
- **`elk-rs` (`be2f0770`) parity**: model parity **1,447 / 1,447** (`drift=0`,
  `tests/model_parity/report.md` refreshed), strict phase-step trace **1,447 / 1,447** (`diverged=0`).
- **Random-graph 9-set ELK Java 0.12.2 parity** (49,802 models): **35,826 / 35,985 (99.56%)** exact
  (`s`/`p` 100%, `v`/`d`/`w` 99.97%, `h` 99.95%, `o` 99.77%, `c` 99.28%, `x` 97.40%; 8/12 root
  algorithms at 0.0% mismatch).
- **Packaging & demo**: `__gmp` = 0 across release CLI, C FFI, and NAPI addon; `@openedges/elk-lean`
  `npm test` **72 / 73** (1 skipped: 4 GB large-memory gate; `convertElkt` 1,796/1,796 identical on
  addon & WASM); NAPI realworld **550 / 550** (`1.75 s`); WASM (`20.95 MB`, `BUILD_INFO.json`
  `"0.12.2"`) realworld **550 / 550** (`2.77 s`, `41.9 MiB` flat) & `web_smoke.mjs` pass;
  `elk-lean-live@0.12.2` build & `npm test` **106 / 106** (45/45 examples CLI-identical);
  `bump_version.py --check` (`0.12.2`) & `publish_npm.sh --dry-run --expect-version 0.12.2`
  (6 packages including `win32-x64-msvc`) pass.

## [0.12.1] - 2026-11-30

Aligned with upstream **Eclipse Layout Kernel 0.12.1** (`external/elk` `3aa3b9fb`, Maven Central
`org.eclipse.elk:*:0.12.1`) and **elkjs 0.12.1** (`external/elkjs` `624ae90a`), together with
comprehensive bit-identical performance optimisations across all algorithms, JSON I/O, parallel
layout, WebAssembly, and native release builds.

### Upstream 0.12.1 alignment
- **Deterministic opposing two-side self-loop side order (`eclipse-elk/elk#1188`)**:
  `Elk.Alg.Layered.Intermediate.Loops.Routing.RoutingDirector.determineTwoSideOpposingLoopRoutes`
  already ordered opposing sides deterministically (`NORTH < EAST < SOUTH < WEST`); updated its
  implementation to an allocation-free inline comparison, updated docstrings and ported
  `RoutingDirectorTest.testOpposingTwoSideLoopUsesDeterministicSideOrder`.
- **`GraphFeature.COMPOUND` description (`eclipse-elk/elk#1202`)**: verified and covered by unit
  tests in `Tests.Graph.All`.
- **elkjs 0.12.1 alignment**: DisCo algorithm support and hoisted `FakeWorker` were already present
  in `elk-lean` and `plugins/org.eclipse.elk.js/js/elk-worker.js`.
- **Version tooling**: `scripts/bump_version.py` now also updates and validates
  `plugins/org.eclipse.elk.ffi/c/elk_lean.c` (`elk_lean_version`) and
  `plugins/org.eclipse.elk.live/package-lock.json`; `plugins/org.eclipse.elk.wasm/tools/build.py`
  reads `elk_lean_version` directly from `lakefile.lean` for `BUILD_INFO.json`; `napi.test.mjs`
  checks `addon.version` against `package.json`.

### Performance (bit-identical output)
- **Overall benchmark gains (Apple M1, vs `elk-rs` `rust_api`, 3-round min)**:
  - **Lake development build** (`tests/perf/report.md`): 26-scenario synthetic geometric mean
    **0.50x** (improved from 0.71x; all 26 scenarios −5.9% to −54.1%); 1,447-model corpus total
    **0.84x** (per-model geometric mean **0.78x**).
  - **Release build (ThinLTO + full PGO + Darwin Fast TLS, no GMP)** (`tests/perf/release/report.md`):
    26-scenario synthetic geometric mean **0.45x** vs `rust_api` and **0.58x** vs `rust_native`
    (all 26 scenarios faster than JSON-free `rust_native`); 1,447-model corpus sequential total
    **0.69x** (per-model geometric mean **0.62x**, **1,447 / 1,447 faster than `rust_api`**, max
    0.89x) and parallel `--threads 8` total **0.58x** (`2,086.7 ms` vs `3,596.1 ms`).
- **Force & Stress** (`FruchtermanReingoldModel`, `AbstractForceModel`, `StressMajorization`):
  sparse `UInt32`+`FloatArray` CSR connections replacing dense $O(N^2)$ matrices, branchless
  2-row register-tiled chunks enabling Clang NEON 2-wide `fsqrt.2d`/`fdiv.2d` while preserving
  exact IEEE-754 left-to-right scalar accumulation, `@[noinline]` kernel boundaries, and CSR /
  single-insert Dijkstra + proved `FloatArray.uget` loops in `StressMajorization` —
  `force_xlarge` **133.6 → 56.0 ms (2.39x)**, `stress_xlarge` **186.7 → 94.9 ms (1.97x)**.
- **Layered P5 orthogonal routing** (`Elk.Alg.Layered.P5Edges.Orthogonal.*`): dual-mode flat edge
  pool (append-only chunks + lazy doubly-linked `swap_remove`-preserving mode), 1-word packed CSR
  cycle detection & topological numbering, SoA `(1,1)` dependency fast path, and fused
  `breakCyclesAndNumberOrFallback` — `layered_xlarge` P5 instructions −25%, 1,000-port dense node
  RSS **67.1 → 42.7 MB (−36.3%)**.
- **Layered P3 crossing minimization** (`Elk.Alg.Layered.P3Order.*`): flattened per-side CSR
  snapshot (`nodeSidePortIds`, `portSingleEnd`), reused unboxed `FloatArray` Fenwick tree &
  stamped port positions, bipartite layer-pair fast path, single-side in-place sort, and
  layer-batched port distribution — `layered_xlarge` combined with P5 drops to **141.8 ms** (Lake)
  / **127.5 ms** (release, **0.44x** vs `rust_api`).
- **JSON I/O & NodeSpacing** (`Elk.Json.*`, `Elk.Alg.Common.NodeSpacing.*`,
  `InnermostNodeMarginCalculator`): inline `UInt32` cell slots, allocation-free label placement
  bitmasks, direct arena margin calculators with RC=1 updates, length-first JSON key matching,
  fused `parseObjectMembersU`, single-pass capacity pre-sizing, and exclusive-owner overlay DFS —
  `rectpacking_xlarge` −20.5% instructions, `mrtree_xlarge` −17.7%, `radial_xlarge` −6.1%.
- **Parallel layout** (`Elk.Core.Parallel.*`, `RecursiveGraphLayoutEngine`): extended parallel
  execution to independent `stopHierarchy` / algorithm-switch units inside `INCLUDE_CHILDREN` BFS
  with exact post-exception / fallback `HIERARCHY_HANDLING` restoration, single-pass
  `computeOwnership`, per-kind `Remap` skipping, and linear `minMaxCuts` — `INCLUDE_CHILDREN`
  hierarchical graphs speed up **2.23x–3.10x**, parallel corpus batch RSS **−12%**.
- **WebAssembly** (`plugins/org.eclipse.elk.wasm`): diagnosed and fixed the previous `-flto`
  `10/550 unreachable` trap (caused by Lean 4.35.0 C/C++ ABI signature mismatch on
  `lean_byte_array_copy_slice` `uint8_t` vs `bool` and `lean_io_create_temp{file,dir}` 0-arg vs
  1-arg) via `c/lean_wasm_runtime.cpp`, enabling `LEAN_MIMALLOC` + selective ThinLTO — realworld
  550/550 runs in **2.61 s** (`41.9 MiB` flat) with `0` `wasm-ld` warnings.
- **Native Windows (`win32-x64-msvc`) support** (`plugins/org.eclipse.elk.napi/src/elk_napi.c`,
  `scripts/build_runtime_nogmp.sh`, `scripts/build_ffi.sh`, `scripts/build_napi.sh`,
  `.github/workflows/{ci,release}.yml`): added GMP-free runtime, C API, CLI (`elk.exe`), and
  Node.js native addon (`@openedges/elk-lean-win32-x64-msvc`) builds using MSYS2 `CLANG64`
  (static `libc++`/`libc++abi`/`libunwind`/`libpthread`, System32 import libraries only, dynamic
  `GetProcAddress` Node-API symbol resolution with no `node.lib` or delay-load hook dependency).
- **Native runtime & CI release builds** (`scripts/build_runtime_nogmp.sh`,
  `scripts/build_release.sh`, `.github/workflows/release.yml`): added the same C/C++ LTO ABI
  bridge to `libleanrt_nogmp.a`, added a self-checked Apple arm64 `pthread_key_create` direct TSD
  slot cache (`ELK_DARWIN_FAST_TLS=1`, eliminating `_tlv_get_addr` thunks for −3% to −6% on small
  models), enabled full-module PGO (`ELK_PGO_EXCLUDE=""`), fixed `build_release.sh --check` to
  compare all 26 synthetic scenarios, and enabled ThinLTO + PGO + Fast TLS on macOS runners in
  `.github/workflows/release.yml`.

### Verification status
- `lake build`: 0 warnings, 0 errors; forbidden patterns 0. `lake test`: **17,478 passed, 0 failed**
  (1 skipped: BK oracle replay).
- **Result parity against unmodified ELK Java 0.12.1** (corpus of 1,998 models, 1,997 compared; 1
  fails identically on both sides): **1,996 / 1,997 exact (tolerance 0)** — the only drift is
  `tickets/layered/213_componentsCompaction.elkt` (deliberate finite result where Java yields NaN);
  forward vs reverse Java 0.12.1 runs show **0** geometry-varying models.
- **Parallel layout & release CLI byte identity**: sequential (`ELK_LEAN_THREADS=1`), default,
  forced (`ELK_LEAN_PAR_MIN_WORK=0`) and ThinLTO + PGO + Fast TLS release CLI outputs are
  **1,997 / 1,997** byte-identical across the Java corpus, and all **196,407 / 196,407** layered
  phase-step trace files are SHA-256 identical to the pre-optimisation 0.12.1 baseline.
- **Layered phase-step traces against ELK Java 0.12.1** (tolerance 0, strict order): **1,823 / 1,997**
  full match (all 7 self-loop trace divergences from 0.12.0 eliminated; remaining 174 are Java-side
  non-finite intermediate port coordinates [170] and `PartitionMidprocessor` port order [4]).
- **ELK Text path against ELK Java 0.12.1**: loader parity **897 / 897** exact; end-to-end layout
  parity (`--defaults` vs Java EMF `--live-defaults`) **894 / 897** (self-loop drift eliminated;
  remaining 2 are the known Java EMF/JSON path bendpoint differences).
- **Random-input parity against ELK Java 0.12.1** (`--seeds 1-10 --sets s,v,d,o,p,c,h,w,x`, 49,802
  graphs): **36,078 / 36,248 (99.53%)** exact where both succeed (`s` 1,205/1,205, `v` 5,759/5,761,
  `d` 5,759/5,761, `o` 5,224/5,236, `p` 1,373/1,373, `c` 5,071/5,104, `h` 2,264/2,271,
  `w` 5,640/5,652, `x` 3,783/3,885); post-optimisation 5-set check (`s1,v1,w1,h1,x1`) **3,000 / 3,000**
  byte-identical.
- **Packaging, WASM and browser demo**: FFI smoke tests pass with `ELK_NO_GMP=1` (`0` `__gmp`
  symbols across release `elk`, `smoke`, `libleanrt_nogmp.a`, and `elk-lean.darwin-arm64.node`),
  npm tests **72 / 73** (1 skipped; `convertElkt` 1,796/1,796 byte-identical on addon and WASM),
  release NAPI addon realworld **550 / 550** (`1.80 s`), WASM realworld **550 / 550** (`2.61 s`,
  `41.9 MiB` flat, `web_smoke.mjs` 9/9, `BUILD_INFO.json` `"0.12.1"`), browser demo
  (`elk-lean-live@0.12.1`) **106 / 106** (45/45 examples identical to CLI), `npm pack --dry-run`
  clean (`@openedges/elk-lean@0.12.1` 18 files `7.9 MB`, `darwin-arm64` 4 files `11.2 MB`),
  `publish_npm.sh --dry-run --expect-version 0.12.1` clean (`5 packages`).
- **Memory**: RSS flat across 50 vs 500 iterations (Lake CLI `17.77 → 17.78 MB`, release CLI
  `16.30 → 16.31 MB`), 0 `PANIC`s.

## [0.12.0] - 2026-11-02

First release: a pure Lean 4 port of the Eclipse Layout Kernel 0.12.0 (reference ELK / elkjs
0.12.0, performance and secondary parity oracle elk-rs 0.12.1 at `eb586b6d`). Published on
2026-11-02: npm `@openedges/elk-lean` with four platform packages, tag `v0.12.0` and its GitHub
Release (native bundles for four platforms and the WASM bundle). The numbers below are the
`AGENTS.md` snapshot of 2026-11-02.

### Delivered
- **ELK port**: all layered phases (P1 cycle breaking to P5 edge routing, 59 intermediate
  processors, components, compound graphs, wrapping, self loops) and the other algorithms: force,
  stress, mrtree, radial, rectpacking, spore (overlap removal and compaction), disco,
  topdownpacking, vertiflex. Option metadata (`known_layout_algorithms/options/categories`)
  follows elk-rs; source layout mirrors the Java plugin structure (one Lean file per Java class).
- **CLI** (`elk`): `layout`, `convert` (`.elkt` parser, `.elkt`/`.elkg` to JSON),
  `algorithms|options|categories`, `bench` (the 26 elk-rs `perf_benchmark` scenarios, same CSV),
  `--trace-dir` layered phase traces (step files named after the Java processor classes), `--version`.
- **C API** (`plugins/org.eclipse.elk.ffi/include/elk_lean.h`, `scripts/build_ffi.sh`): JSON in /
  JSON out layout, metadata queries, error reporting, thread registration; native smoke test.
- **Node.js addon** (`plugins/org.eclipse.elk.napi`, Node-API C, worker_threads capable) and the
  **elkjs-compatible npm package** `@openedges/elk-lean` (`plugins/org.eclipse.elk.js`): native addon with a
  WASM fallback, elkjs API and typings, `workerUrl` worker support with a stack-enlarged
  `worker_threads` Worker for deeply nested or deeply recursive graphs (`workerStackSizeMb`, default
  64 MB), a `threads` option (constructor or per call). JS tests: 72/73 (1 skipped; including the
  three WASM modes, the deep-recursion cases and the thread caps). Addon vs CLI output: 1447/1448
  byte identical.
- **Release build** (`scripts/build_release.sh`): the native CLI and the addon (`build_napi.sh
  --release`) are linked with ThinLTO across the generated C and the GMP-free Lean runtime, with
  profile-guided optimisation from `scripts/build_pgo.sh` (profile under `.reference/pgo/`,
  regenerated, not in git): about 14% less wall time and 17% fewer instructions than the plain
  build on the 26 synthetic scenarios, 20% on the corpus, byte-identical output
  (`docs/build-optimization.md`). The WASM is linked with `-Oz` (6% smaller).
- **GMP-free native runtime**: distributed native artefacts (release CLI, C library bundle, addon)
  link a Lean runtime rebuilt without GMP (`ELK_NO_GMP=1`, `scripts/build_runtime_nogmp.sh`), so
  they contain no LGPL code; output is byte-identical to the toolchain runtime
  (`docs/gmp-licensing.md`).
- **WASM** (`plugins/org.eclipse.elk.wasm`, emscripten 6.0.13, `-sMEMORY64=2`, 4 GB maximum
  memory): Node CJS and browser ESM builds, about 19 MB `.wasm`; realworld corpus 550/550, about
  1.4x the native runtime; an instance that ran out of memory reports a clear error and the npm
  loaders replace it on the next call.
- **`.elkt` conversion API** `convertElkt` on every layer (Lean `Elk.Api.convertElkt`, C
  `elk_lean_convert_elkt(_flags)`, NAPI `convert_elkt`, WASM `backend.convert_elkt`, npm
  `elk.convertElkt(text, { defaults })` in all worker modes): byte-identical to `elk convert` on all
  898 `.elkt` models of elk-models, with the parser's line/column error messages. `elk options
  --choices` adds the enum literals to the option metadata. `spacing.individual` values are parsed
  like Java's `IndividualSpacings.parse` both in `.elkt` and in JSON `layoutOptions` strings (the
  text loader dropped them until 2026-11-02).
- **Browser demo** `plugins/org.eclipse.elk.live`: a server-less replacement for elk-live (ElkGraph
  Web) on the elk-lean WASM Web Worker — Monaco editor with `.elkt` highlighting, parser error
  markers, option/value completion (no hovers, as in elk-live), sprotty graph view following
  elk-live's visual model, elk-live's four pages (landing `index.html`, `elkgraph.html`, `json.html` with JSON5
  input, `examples.html` with the category table of contents and `?e=` links; the ELK version menu
  is replaced by an engine badge), elk-live-compatible links, SVG/JSON export.
  Editor and diagram behaviour match a local build of elk-live state by state (computed styles in
  headless Chrome): Monaco 0.14 editor behaviour (the original `.elkt` grammar; no occurrence
  highlight, bracket colours, sticky scroll or hovers), folding ranges as elk-live's Xtext language
  server computes them (closing brace included, block comments) with Monaco 0.14's fold icons, dark
  mode by CSS inversion of the editor and the examples sidebar, Bootstrap 5.0.0 link and button
  states, the browser's focus ring on the diagram.
  Static `dist/` (about 26 MB, the WASM compresses to about 2 MB); tested in Chrome 156 (122 tests:
  45/45 examples equal the CLI, 94 folding-range cases against the language server's answers,
  headless browser checks of all four pages).
- **Parallel layout** (`docs/parallel-layout.md`, an elk-lean extension): the recursive engine lays
  out independent sibling sub-graphs of a compound graph on Lean tasks and merges them back in
  sibling order, with byte-identical output, traces and error messages in every mode (checked on
  the Java corpus, the phase traces and all random sets with the sequential, default and forced
  settings). Default on for the CLI (`--threads N`, `ELK_LEAN_THREADS`; `elk bench` stays
  sequential) and the addon (`elk_lean_init_threads`, npm `threads`); the WASM build and the Lean
  library stay sequential. Hierarchical ptolemy models: 1.39x in total with 8 threads (large models
  about 2x); connected components of a single layered graph are not parallelised because they share
  one `Random`, as in Java.
- **Development environment**: `mise.toml` pins JDK temurin 21.0.13+9, Maven 3.9.16, Node 24.22.1,
  Rust 1.97.1 and Python 3.14.6 (Lean v4.35.0 comes from elan through `lean-toolchain`) and defines
  `mise run` tasks; `scripts/setup_dev.sh` (`mise run setup`) bootstraps a fresh machine idempotently
  (elan and toolchain, shallow pinned submodules, `lake build` with the 0-warning gate, `lake test`),
  prepares the references on request (`--only oracle|java-baseline|wasm-toolchain`) and reports the
  state of every requirement with `--check`.
- License: EPL-2.0 OR GPL-3.0-or-later, as ELK.

### Verification status
- `lake build`: 0 warnings, 0 errors. `lake test`: 17326 passed, 0 failed (1 skipped: BK oracle
  replay, needs `ELK_BK_ORACLE_TRACES`).
- **Random-input parity against ELK Java** (`scripts/run_random_java_parity.sh`, 12,000 generated
  graphs per run plus option-focused, crossing-minimisation, DisCo, hierarchical model-order and
  feature-coverage variant sets): where both succeed, 5,711 of 5,761 layouts (99.1%) are exact (DisCo set: 5,067 to
  5,073 of 5,104, varying with Java's own run; hierarchical model-order set: 2,175 of 2,271; the
  wrapping / comment box / hypernode / edge-label / spline / BK-alignment set: 5,481/5,652; the
  external-port set (compound-node ports, constraints, labels, cross-hierarchy edges, inside self
  loops): 3,577/3,885, with every Java exception text reproduced except hot-path NPEs whose message HotSpot omits
  (fast throw) and 6 context-dependent ones; the
  rest depend on Java's run context); every input Java rejects fails in elk-lean with Java's
  exception class and message (hot-path exceptions whose message HotSpot omits excepted). Like ELK Java's JSON path, the engine
  does not validate option ranges (out-of-range values reach the algorithm and behave as in Java),
  and object-typed options that Java cannot read from JSON (`labels.labelManager`, manual wrapping
  cuts, ...) are rejected with Java's `IllegalStateException`.
  The remaining differences come from Java's own run context (identity hash codes, `HashSet` and
  `HashMap` orders, thread races, heap-size-dependent errors) and are documented in
  `docs/robustness-random-graphs.md`. To reach this, elk-lean reproduces JDK 21 `TimSort`
  (`Elk.Core.Util.JavaSort`), `HashMap` iteration order (`JavaHashSet`), fdlibm / HotSpot
  `sin`, `cos`, `asin`, `atan2`, `acos`, `log`, and ELK's option defaults per read site.
- **Result parity against unmodified ELK Java 0.12.0** (corpus of 1,998 models, 1,997 compared; 1
  fails identically on both sides): 1,878 exact (tolerance 0). The other 119 depend on the Java
  execution context (see below); against Java with patch 0001 applied all of them match. A baseline
  regenerated on a second machine on 2026-11-02 gives 1,945 exact and 52 drifts, all in that class
  (12 change between Java's forward and reverse runs, 39 match Java with patch 0001, 1 is ticket 213).
- **Layered phase-step traces against ELK Java** (tolerance 0, strict order): 1,817/1,997 match in
  every step. The remaining 180 are caused on the Java side: 170 non-finite intermediate port
  coordinates, 7 self-loop edge orders, 3 partition port orders (details in `HISTORY.md`).
- **ELK Text path against ELK Java** (the elk-live server's path, added 2026-11-02): `elk convert`
  equals ELK Java's own JSON export of the same `.elkt` for 897/897 models (loader parity, tolerance 0),
  and `elk layout --defaults X.elkt` equals ELK Java loading the model through EMF with elk-live's
  default sizes for 893/897 (geometry, tolerance 0); the 3 others are one self-loop identity-hash
  case and two models where ELK Java's EMF path differs from its own JSON path after an identical
  layered run (`701_portLabels`, `724_includeChildrenModelOrder`). All 45 elk-models examples match.
- **Parity against elk-rs** (secondary): model parity 1447/1447 (tolerance 1e-6), strict phase
  trace 1447/1447. Byte identity with elk-rs is 1060/1447; the rest differ only in `-0.0`,
  snapping or values below 4e-12 and are no longer a gate.
- **Performance** vs elk-rs `rust_api` over the 26 synthetic scenarios (sequential `elk bench`): geometric mean 0.71x
  (layered 0.82 to 0.99x, force 0.80 to 0.87x, stress 0.96 to 1.03x, mrtree 0.64 to 0.70x,
  rectpacking 0.57 to 0.65x, radial 0.15 to 0.69x, edge routing 0.84 to 0.96x, crossing
  minimisation 0.91 to 0.95x, hierarchy 0.86 to 0.96x; mrtree and radial follow Java's full
  algorithms and stay at about 0.7x and 0.2 to 0.7x); JSON parse, import, transfer and print
  take about 40% of mrtree_xlarge and 20% of radial_xlarge after the overlay transfer and the
  importer's member masks (the output buffer is sized from the laid-out graph, not 4x the input);
  over the 1,447 corpus models 0.88x in total and 0.83x per model (geometric mean; with 8 threads the
  corpus total is 0.85x of the sequential time and the hierarchical ptolemy models 0.71x; the slowest
  are small interactive models below 0.2 ms, ticket 213 and the model-order example, all below
  about 1.7x after the pure model-order comparators and the pure scanline compaction kernel). Repeated layouts keep RSS flat; the orthogonal router's dependency table is packed
  (24 B per dependency), so a node with 5,000 ports peaks at 648 MB instead of 1.2 GB. 5% regression gate baseline: `tests/perf/baseline_lean_api.csv`.

### Known differences
All remaining differences to unmodified ELK Java 0.12.0 are cases where Java's own result depends
on its run context, plus two deliberate choices; every deterministic difference found by the
corpus and by the random sets (including the feature-coverage set `w`) has been fixed, and the
modules no longer follow elk-rs where it deviated from Java (`docs/robustness-random-graphs.md`
§21 lists the resolution of each former note).
- **Java run context** (not reproducible: no two Java runs agree either): a few `HashMap`/`HashSet`s
  are keyed by objects without their own `hashCode` (self-loop port sides, partition members,
  parallel end-label groups, DisCo extension edges, radial next-level sets), so their order
  depends on identity hash codes handed out earlier in the JVM; exceptions thrown inside DisCo's
  parallel streams lose or wrap their message on worker threads; HotSpot omits the message of
  hot-path exceptions (fast throw); `StackOverflowError` depth and out-of-memory depend on the
  JVM's stack and heap; SPOrE uses `Math.random()` for nodes at the same centre. elk-lean uses the
  enumeration / insertion order, which equals Java with a one-line patch (patch 0001) and equals
  one of the observed Java results (corpus: 170 of 172 varying models; the 119 context-dependent
  corpus models are listed in `HISTORY.md`).
- **Deliberate choices**: Java's Gson writes `NaN` literals into the JSON where a layout produced
  non-finite coordinates; elk-lean writes `null` (same numbers otherwise). For
  `tickets/layered/213_componentsCompaction.elkt` unmodified Java emits NaN coordinates; elk-lean
  keeps a finite result. Inputs on which Java does not terminate (`WEDGE_COMPACTION`,
  `STRETCH_WIDTH` layering on some graphs) are not reproduced.
- **Unreachable code**: `LabelManagementProcessor` cannot be reached through JSON, elkjs or the
  CLI (Java's JSON importer rejects `labels.labelManager`, and so does elk-lean); it is covered by
  unit tests only.
- **topdownpacking** is registered by Java ELK but not by elk-rs/elkjs; elk-lean registers it as
  a Lean extension at rank 100, after the nine elk-rs algorithms (order layered, disco, force,
  mrtree, radial, rectpacking, spore, stress, vertiflex).
- 3 interactive models give different output with and without `--trace-dir`: tracing forces the
  layered algorithm (closed as intended behaviour, see `HISTORY.md`).
- Phase-trace step files are named after the Java processor classes; the elk-rs comparison maps
  the five differently named elk-rs processors through an alias table.
- `FixedAlignment` literals are the Java constant names (`LEFTUP`, `RIGHTUP`, `LEFTDOWN`, `RIGHTDOWN`);
  elk-rs reports `LEFT_UP` etc. Both spellings are accepted on input.

### Platforms and limits
- npm packages `@openedges/elk-lean` and `@openedges/elk-lean-<triple>` and the native bundles of
  the GitHub Release exist for darwin-arm64, darwin-x64, linux-x64-gnu and linux-arm64-gnu, all
  built and tested by GitHub Actions (`ci.yml` on Linux x64 and macOS arm64, `release.yml` on the
  four platforms, including the GMP-free runtime and the addon's parallel layout). Later versions
  are published by `release.yml` through npm Trusted Publishing.
- Not yet available: `linux-x64-musl` (no musl Lean toolchain) and `win32-x64-msvc` (no Windows
  branch in `build_napi.sh`) stay templates.
- Linux bundles and addons link libstdc++ and libgcc statically and need the glibc of the
  `ubuntu-latest` runner image or newer.
- The release bundles are built without the PGO profile (macOS: ThinLTO release build; Linux: the
  Lake build relinked with the GMP-free runtime); `scripts/build_release.sh` with a local profile
  is faster (`docs/build-optimization.md`).
- Parallel layout speed-ups were measured on macOS arm64 only; Linux CI checks that the output is
  byte-identical for every thread count.
- The browser demo (https://openedges.github.io/elk-lean/, deployed by `pages.yml`) was tested in
  Chrome; Firefox and Safari were not tested.

## Project scaffold (pre-release history)

### ELK Porting
- Project scaffold for the ELK 0.12.0 port (Phase 0): Lake package with one
  library per ELK plugin, C helper shim, CLI and test driver stubs, reference
  submodules pinned to ELK/elkjs 0.12.0, elk-rs 0.12.1 oracle build scripts.
