import Tests.Framework
import Tests.JsonCompare
import Elk.Api
import Elk.Alg.Force
/-!
# Tests of the force and stress layouts (`org.eclipse.elk.alg.force`)

* `force.import`: ports of `force_import_test.rs` (import, `ComponentsProcessor.split`);
* `force.meta`: the option and algorithm metadata of `ForceMetaDataProvider`/`StressMetaDataProvider`;
* `force.formulas`: the force formulas of the models, `wiggle`, shortest paths of the stress layout;
* `force.layout`: layouts selected through directly stored properties (the Eades model and the stress
  `DIMENSION` cannot be selected from JSON, see `ForceMetaDataProvider`), determinism, errors;
* `force.fixtures`: every `tests/fixtures/force/<name>.json` is laid out with `Elk.Api.layoutJson` and
  must equal the elk-rs oracle output `<name>.expected.json` byte for byte. If the environment
  variable `ELK_FORCE_DUMP_DIR` is set, the actual outputs are also written there as
  `<name>.json` (for `scripts/compare_model_parity_layouts.py`).

`Elk.Api` links this plugin only through its import of `Elk.Alg.Force`; the suite imports the plugin
directly, so the providers and the metadata are registered in the test binary either way.

Re-pinned fixtures (RJ1, ELK Java 0.12.0 as the reference): `force_ports_seed3` holds ELK Java's exception text (`<name>.error.txt`) since RJ1.
Since FEL every `force`/`force_enum` expectation that ELK Java 0.12.0 produces equally is pinned to
the elk-lean output equal to Java at tolerance 0 (`opt_java_status.tsv`): `force_rand15_labels_bends`,
`eades_samepos_interactive` and `eades_rand15_labels_seed13` differed from Java in elk-rs (label
positions of repeated edges, the Eades model's separation of coinciding particles), the Eades fixtures
and two snapped stress/force ones by ulps (`Math.log` is fdlibm's, `javaLog`).
* `force.fixtures.java`: inputs of `tests/fixtures/force/java/` against ELK Java at tolerance 0.
-/
namespace Tests.Force

open Tests Elk Elk.Graph Elk.Core Elk.Core.Math Elk.Core.Util Elk.Core.Options Elk.Core.Data
open Elk.Alg.Force Elk.Alg.Force.Graph Elk.Alg.Force.Model Elk.Alg.Force.Options Elk.Alg.Force.Stress

/-! ### Helpers -/

/-- Substring test. -/
private def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- `force_import_test.rs::create_elk_graph`: a root with three nodes and two labelled edges
`n1 -> n2` ("test") and `n1 -> n3` ("test2"). -/
private def addImportGraph (g : ElkGraph) (root : NodeId) : ElkGraph × Array NodeId := Id.run do
  let (g, n1) := g.createNode (some root)
  let (g, n2) := g.createNode (some root)
  let (g, n3) := g.createNode (some root)
  let (g, e1) := ElkGraphUtil.createSimpleEdge g (.node n1) (.node n2)
  let (g, _) := g.createLabel (some (.edge e1)) "test"
  let (g, e2) := ElkGraphUtil.createSimpleEdge g (.node n1) (.node n3)
  let (g, _) := g.createLabel (some (.edge e2)) "test2"
  return (g, #[n1, n2, n3])

/-- Imports the graph below `root` into an `FGraph`. -/
private def importFGraph (g : ElkGraph) (root : NodeId) : IO FGraph := do
  LayoutMetaDataService.ensureInitialized
  let (fg, _) ← ElkM.run (ElkGraphImporter.importGraph root) g
  return fg

/-- Lays out the graph with the engine; returns the final graph. -/
private def layoutGraph (g : ElkGraph) (root : NodeId) : IO ElkGraph := do
  Elk.Api.ensureInitialized
  let (_, g) ← ElkM.run (RecursiveGraphLayoutEngine.layout root ProgressMonitor.null) g
  return g

/-- The rounded `(x, y)` strings of the children of `root` (deterministic comparison key). -/
private def positions (g : ElkGraph) (root : NodeId) : Array (Float × Float) :=
  (g.node root).children.map fun c => ((g.node c).x, (g.node c).y)

/-- Exact equality of two position lists. -/
private def samePositions (a b : Array (Float × Float)) : Bool :=
  a.size == b.size && (a.zip b).all fun ((x1, y1), (x2, y2)) => x1 == x2 && y1 == y2

/-- A chain `n0 - n1 - ... - n(k-1)` of 30x30 nodes below a root that runs `algorithm` with `seed`. -/
private def chainGraph (algorithm : String) (k : Nat) (seed : Int) : ElkGraph × NodeId × Array NodeId := Id.run do
  let (g, root) := ElkGraphUtil.createGraph
  let g := g.setNodeProp root CoreOptions.ALGORITHM algorithm
  let g := g.setNodeProp root CoreOptions.RANDOM_SEED seed
  let mut g := g
  let mut ns : Array NodeId := #[]
  for _ in [0:k] do
    let (g', n) := g.createNode (some root)
    g := g'.modifyNode n (·.setSize ⟨30.0, 30.0⟩)
    ns := ns.push n
  for i in [0:k - 1] do
    let (g', _) := ElkGraphUtil.createSimpleEdge g (.node ns[i]!) (.node ns[i + 1]!)
    g := g'
  return (g, root, ns)

/-! ### Ports of `force_import_test.rs` -/

/-- `force_import_test.rs`. -/
def importTests : Suite := suite "force.import" do
  -- test_import
  let (g, root) := ElkGraphUtil.createGraph
  let (g, _) := addImportGraph g root
  let fg ← importFGraph g root
  checkEq "test_import: nodes" fg.nodes.size 3
  checkEq "test_import: edges" fg.edges.size 2
  checkEq "test_import: labels" fg.labels.size 2
  -- two components: the children and edges of two such graphs below one root
  let (g2, root2) := ElkGraphUtil.createGraph
  let (g2, _) := addImportGraph g2 root2
  let (g2, _) := addImportGraph g2 root2
  let fg2 ← importFGraph g2 root2
  -- test_separate_connected_components
  let graphs := ComponentsProcessor.split { fg2 with props := fg2.props.set ForceOptions.SEPARATE_CONNECTED_COMPONENTS true }
  checkEq "separate: 2 components" graphs.size 2
  for (comp, i) in graphs.zipIdx do
    checkEq s!"separate: component {i} nodes" comp.nodes.size 3
    checkEq s!"separate: component {i} edges" comp.edges.size 2
    checkEq s!"separate: component {i} labels" comp.labels.size 2
  -- test_do_not_separate_connected_components
  let graphs := ComponentsProcessor.split { fg2 with props := fg2.props.set ForceOptions.SEPARATE_CONNECTED_COMPONENTS false }
  checkEq "no separation: 1 component" graphs.size 1
  checkEq "no separation: nodes" graphs[0]!.nodes.size 6
  checkEq "no separation: edges" graphs[0]!.edges.size 4
  checkEq "no separation: labels" graphs[0]!.labels.size 4
  -- Java object identity (FEL): the closing edge of a cycle is listed twice by the DFS of `split`;
  -- Java then holds the same `FEdge` twice and its `FLabel` twice, the copy repeats their ids
  let (t, troot) := ElkGraphUtil.createGraph
  let (t, a) := t.createNode (some troot)
  let (t, b) := t.createNode (some troot)
  let (t, c) := t.createNode (some troot)
  let (t, ab) := ElkGraphUtil.createSimpleEdge t (.node a) (.node b)
  let (t, _) := t.createLabel (some (.edge ab)) "ab"
  let (t, bc) := ElkGraphUtil.createSimpleEdge t (.node b) (.node c)
  let (t, _) := t.createLabel (some (.edge bc)) "bc"
  let (t, ca) := ElkGraphUtil.createSimpleEdge t (.node c) (.node a)
  let (t, _) := t.createLabel (some (.edge ca)) "ca"
  let ft ← importFGraph t troot
  let comps := ComponentsProcessor.split ft
  checkEq "cycle: one component" comps.size 1
  let comp := comps[0]!
  -- DFS from a: edge list [ca, bc, ab, ca], label list [ca, bc, ab, ca]
  checkEq "cycle: edge list repeats the closing edge" comp.edges.size 4
  checkEq "cycle: three edge copies" comp.arena.edgeSource.size 3
  check "cycle: first and last edge entry are the same edge" (comp.edges[0]! == comp.edges[3]!)
  checkEq "cycle: label list repeats the closing edge's label" comp.labels.size 4
  checkEq "cycle: three label copies" comp.arena.labelCount 3
  check "cycle: first and last label entry are the same label" (comp.labels[0]! == comp.labels[3]!)
  checkEq "cycle: the repeated edge keeps one label" (comp.arena.edgeLabels[comp.edges[0]!.idx]!).size 1
  let ident := ParticleIdentity.ofParticles comp.particleIds
  check "cycle: the particle list has a repeated label" ident.hasRepeats
  checkEq "cycle: its other entry" (ident.others 3) #[6]
  checkEq "cycle: first entry of the repeat" (ident.first[6]!).toNat 3

/-! ### Import details -/

/-- Importer: sizes, centre positions, `PORT_CONSTRAINTS`, hyperedges, ignored edges. -/
def importerTests : Suite := suite "force.importer" do
  LayoutMetaDataService.ensureInitialized
  let (g, root) := ElkGraphUtil.createGraph
  let (g, n1) := g.createNode (some root)
  let (g, n2) := g.createNode (some root)
  let (g, sub) := g.createNode (some n2)
  let g := g.modifyNode n1 fun n => { n with x := 10.0, y := 20.0, width := 40.0, height := 0.0 }
  let g := g.modifyNode n2 fun n => { n with x := 100.0, y := 5.0, width := 0.0, height := 30.0 }
  let (g, _) := ElkGraphUtil.createSimpleEdge g (.node n1) (.node n2)
  let (g, _) := ElkGraphUtil.createSimpleEdge g (.node n1) (.node n1)
  let (g, _) := ElkGraphUtil.createSimpleEdge g (.node n1) (.node sub)
  let (fg, g') ← ElkM.run (ElkGraphImporter.importGraph root) g
  checkEq "nodes" fg.nodes.size 2
  checkEq "edges: self loop and hierarchical edge are skipped" fg.edges.size 1
  let a := fg.arena
  checkFloat "centre x" (a.nodePosition[0]!).x 30.0
  checkFloat "centre y" (a.nodePosition[0]!).y 20.0
  checkFloat "size at least 1: width" (a.nodeSize[0]!).x 40.0
  checkFloat "size at least 1: height" (a.nodeSize[0]!).y 1.0
  checkFloat "size at least 1: width 2" (a.nodeSize[1]!).x 1.0
  check "origin of the graph" (fg.origin == some (Origin.elkNode root))
  check "origin of node 0" (a.nodeOrigin[0]! == some (Origin.elkNode n1))
  check "port constraints are FREE afterwards" (((g'.node n1).props.get CoreOptions.PORT_CONSTRAINTS) == some PortConstraints.free)
  -- hyperedge
  let (h, hroot) := ElkGraphUtil.createGraph
  let (h, a1) := h.createNode (some hroot)
  let (h, a2) := h.createNode (some hroot)
  let (h, a3) := h.createNode (some hroot)
  let (h, _) := ElkGraphUtil.createHyperedge h #[.node a1] #[.node a2, .node a3]
  try
    let _ ← ElkM.run (ElkGraphImporter.importGraph hroot) h
    report "hyperedge: rejected" false
  catch e =>
    check "hyperedge: message" (has (toString e) "UnsupportedGraphException: Graph must not contain hyperedges.")

/-! ### Metadata -/

private def isDouble (v : Option PropValue) (x : Float) : Bool :=
  match v with | some (.double y) => y == x | _ => false

private def isInt (v : Option PropValue) (x : Int) : Bool :=
  match v with | some (.int y) => y == x | _ => false

private def isBool (v : Option PropValue) (x : Bool) : Bool :=
  match v with | some (.bool y) => y == x | _ => false

/-- Looks up an option by id (reports a failure and returns a dummy if missing). -/
private def opt (id : String) : TestM LayoutOptionData := do
  match ← LayoutMetaDataService.getOptionData id with
  | some d => return d
  | none =>
    report s!"option {id} registered" false
    return { id }

/-- `force_meta_data_provider.rs` / `stress_meta_data_provider.rs`. -/
def metaTests : Suite := suite "force.meta" do
  Elk.Api.ensureInitialized
  let some force ← LayoutMetaDataService.getAlgorithmData "org.eclipse.elk.force"
    | report "algorithm force registered" false
  checkEq "force: name" force.name "ELK Force"
  checkEq "force: category" (force.categoryId.getD "") "org.eclipse.elk.force"
  checkEq "force: bundle" (force.definingBundleId.getD "") "org.eclipse.elk.alg.force"
  checkEq "force: preview" (force.previewImagePath.getD "") "images/force_layout.png"
  check "force: features" (force.supportedFeatures == EnumSet.of #[.multiEdges, .edgeLabels])
  check "force: description" (has force.description "Currently the original Eades model and the Fruchterman - Reingold model are supported.")
  checkEq "force: known options" force.knownOptionIds
    #[CoreOptions.PRIORITY.id, CoreOptions.SPACING_NODE_NODE.id, CoreOptions.SPACING_EDGE_LABEL.id,
      CoreOptions.ASPECT_RATIO.id, CoreOptions.RANDOM_SEED.id, CoreOptions.SEPARATE_CONNECTED_COMPONENTS.id,
      CoreOptions.PADDING.id, CoreOptions.INTERACTIVE.id, CoreOptions.PORT_CONSTRAINTS.id,
      CoreOptions.EDGE_LABELS_INLINE.id, CoreOptions.OMIT_NODE_MICRO_LAYOUT.id,
      CoreOptions.NODE_SIZE_FIXED_GRAPH_SIZE.id, CoreOptions.NODE_SIZE_OPTIONS.id,
      CoreOptions.NODE_SIZE_CONSTRAINTS.id, CoreOptions.NODE_LABELS_PLACEMENT.id,
      CoreOptions.PORT_LABELS_PLACEMENT.id, "org.eclipse.elk.force.model", "org.eclipse.elk.force.temperature",
      "org.eclipse.elk.force.iterations", "org.eclipse.elk.force.repulsion",
      "org.eclipse.elk.force.repulsivePower", CoreOptions.TOPDOWN_LAYOUT.id,
      CoreOptions.TOPDOWN_SCALE_FACTOR.id, CoreOptions.TOPDOWN_HIERARCHICAL_NODE_WIDTH.id,
      CoreOptions.TOPDOWN_HIERARCHICAL_NODE_ASPECT_RATIO.id, CoreOptions.TOPDOWN_NODE_TYPE.id]
  check "force: PRIORITY default 1" (isInt (force.defaultValueRaw CoreOptions.PRIORITY.id) 1)
  check "force: SPACING_NODE_NODE default 80" (isDouble (force.defaultValueRaw CoreOptions.SPACING_NODE_NODE.id) 80.0)
  check "force: SPACING_EDGE_LABEL default 5" (isDouble (force.defaultValueRaw CoreOptions.SPACING_EDGE_LABEL.id) 5.0)
  -- Java `supports org.eclipse.elk.aspectRatio = 1.6f` (the float widened to double; elk-rs: 1.6)
  check "force: ASPECT_RATIO default 1.6f" (isDouble (force.defaultValueRaw CoreOptions.ASPECT_RATIO.id) 1.600000023841858)
  check "force: RANDOM_SEED default 1" (isInt (force.defaultValueRaw CoreOptions.RANDOM_SEED.id) 1)
  check "force: SEPARATE_CONNECTED_COMPONENTS default true" (isBool (force.defaultValueRaw CoreOptions.SEPARATE_CONNECTED_COMPONENTS.id) true)
  check "force: PADDING default 50" (force.defaultValue CoreOptions.PADDING == some (ElkPadding.ofAny 50.0))
  check "force: EDGE_LABELS_INLINE default false" (isBool (force.defaultValueRaw CoreOptions.EDGE_LABELS_INLINE.id) false)
  check "force: TOPDOWN_NODE_TYPE default" (force.defaultValue CoreOptions.TOPDOWN_NODE_TYPE == some TopdownNodeTypes.hierarchicalNode)
  let some stress ← LayoutMetaDataService.getAlgorithmData "org.eclipse.elk.stress"
    | report "algorithm stress registered" false
  checkEq "stress: name" stress.name "ELK Stress"
  checkEq "stress: category" (stress.categoryId.getD "") "org.eclipse.elk.force"
  checkEq "stress: preview" (stress.previewImagePath.getD "") "images/stress_layout.png"
  check "stress: no features" (stress.supportedFeatures == EnumSet.empty)
  checkEq "stress: known options" stress.knownOptionIds
    #[CoreOptions.INTERACTIVE.id, CoreOptions.EDGE_LABELS_INLINE.id, CoreOptions.NODE_SIZE_CONSTRAINTS.id,
      CoreOptions.NODE_SIZE_MINIMUM.id, CoreOptions.NODE_SIZE_OPTIONS.id, CoreOptions.NODE_LABELS_PLACEMENT.id,
      CoreOptions.OMIT_NODE_MICRO_LAYOUT.id, CoreOptions.PORT_LABELS_PLACEMENT.id,
      "org.eclipse.elk.stress.fixed", "org.eclipse.elk.stress.dimension", "org.eclipse.elk.stress.epsilon",
      "org.eclipse.elk.stress.iterationLimit", "org.eclipse.elk.stress.desiredEdgeLength"]
  check "stress: EDGE_LABELS_INLINE default true" (isBool (stress.defaultValueRaw CoreOptions.EDGE_LABELS_INLINE.id) true)
  -- the force category lists both algorithms
  let some cat ← LayoutMetaDataService.getCategoryData "org.eclipse.elk.force"
    | report "category force registered" false
  check "category lists force" (cat.layouters.contains "org.eclipse.elk.force")
  check "category lists stress" (cat.layouters.contains "org.eclipse.elk.stress")
  -- options
  let model ← opt "org.eclipse.elk.force.model"
  check "MODEL: enum" (model.type == .enum)
  check "MODEL: default FRUCHTERMAN_REINGOLD" (model.defaultValue.bind (PropCodec.dec : PropValue → Option ForceModelStrategy) == some .fruchtermanReingold)
  check "MODEL: parents" (model.targets == EnumSet.of #[.parents])
  checkEq "MODEL: name" model.name "Force Model"
  -- Java registers the enum class (choices and parser); elk-rs had neither (agent OPT)
  check "MODEL: parser (Java)" model.parser.isSome
  checkEq "MODEL: choices (Java)" model.choices #["EADES", "FRUCHTERMAN_REINGOLD"]
  let iterations ← opt "org.eclipse.elk.force.iterations"
  check "ITERATIONS: int default 300" (iterations.type == .int && isInt iterations.defaultValue 300)
  check "ITERATIONS: lower bound 1" (match iterations.lowerBound with | some b => !b.isExclusive && isInt (some b.value) 1 | none => false)
  let rp ← opt "org.eclipse.elk.force.repulsivePower"
  check "REPULSIVE_POWER: edges, default 0, lower bound 0"
    (rp.targets == EnumSet.of #[.edges] && isInt rp.defaultValue 0
      && (match rp.lowerBound with | some b => !b.isExclusive && isInt (some b.value) 0 | none => false))
  let temp ← opt "org.eclipse.elk.force.temperature"
  check "TEMPERATURE: double 0.001, exclusive lower bound 0"
    (temp.type == .double && isDouble temp.defaultValue 0.001
      && (match temp.lowerBound with | some b => b.isExclusive && isDouble (some b.value) 0.0 | none => false))
  let rep ← opt "org.eclipse.elk.force.repulsion"
  check "REPULSION: double 5.0, exclusive lower bound 0"
    (rep.type == .double && isDouble rep.defaultValue 5.0
      && (match rep.lowerBound with | some b => b.isExclusive && isDouble (some b.value) 0.0 | none => false))
  let fixed ← opt "org.eclipse.elk.stress.fixed"
  check "FIXED: boolean, nodes, default false"
    (fixed.type == .boolean && fixed.targets == EnumSet.of #[.nodes] && isBool fixed.defaultValue false)
  let del ← opt "org.eclipse.elk.stress.desiredEdgeLength"
  check "DESIRED_EDGE_LENGTH: double 100, parents+edges"
    (del.type == .double && isDouble del.defaultValue 100.0 && del.targets == EnumSet.of #[.parents, .edges])
  let dim ← opt "org.eclipse.elk.stress.dimension"
  check "DIMENSION: enum default XY, parser (Java)"
    (dim.type == .enum && dim.defaultValue.bind (PropCodec.dec : PropValue → Option Dimension) == some .xy && dim.parser.isSome)
  checkEq "DIMENSION: choices (Java)" dim.choices #["XY", "X", "Y"]
  let eps ← opt "org.eclipse.elk.stress.epsilon"
  check "EPSILON: double 0.001" (eps.type == .double && isDouble eps.defaultValue 0.001)
  let lim ← opt "org.eclipse.elk.stress.iterationLimit"
  check "ITERATION_LIMIT: int MAX_VALUE" (lim.type == .int && isInt lim.defaultValue 2147483647)
  -- Java names of the enums
  checkEq "ForceModelStrategy names" ((ElkEnum.values : Array ForceModelStrategy).map ElkEnum.javaName) #["EADES", "FRUCHTERMAN_REINGOLD"]
  checkEq "Dimension names" ((ElkEnum.values : Array Dimension).map ElkEnum.javaName) #["XY", "X", "Y"]

/-! ### Formulas -/

/-- The force formulas, `wiggle` and the shortest paths / weights of the stress layout. -/
def formulaTests : Suite := suite "force.formulas" do
  -- Eades
  checkFloat "Eades.repulsive(2, 5) = 1.25" (EadesModel.repulsive 2.0 5.0) 1.25
  checkFloat "Eades.repulsive(0, 5) = 500" (EadesModel.repulsive 0.0 5.0) 500.0
  checkFloat "Eades.attractive(160, 80) = ln 2" (EadesModel.attractive 160.0 80.0) (Float.log 2.0)
  checkFloat "Eades.attractive(0, 80) = -100" (EadesModel.attractive 0.0 80.0) (-100.0)
  -- Fruchterman-Reingold
  checkFloat "FR.repulsive(4, 2) = 1" (FruchtermanReingoldModel.repulsive 4.0 2.0) 1.0
  checkFloat "FR.repulsive(0, 2) = 400" (FruchtermanReingoldModel.repulsive 0.0 2.0) 400.0
  checkFloat "FR.attractive(4, 2) = 8" (FruchtermanReingoldModel.attractive 4.0 2.0) 8.0
  -- wiggle: x + (r * a - a / 2) with the draws of java.util.Random(1)
  let r := Random.ofInt 1
  let (dx, r1) := r.nextDouble
  let (dy, r2) := r1.nextDouble
  let (v, r3) := wiggle ⟨3.0, -4.0⟩ r 1.0
  check "wiggle x" (v.x == 3.0 + (dx * 1.0 - 1.0 / 2.0))
  check "wiggle y" (v.y == -4.0 + (dy * 1.0 - 1.0 / 2.0))
  check "wiggle advances the generator twice" (r3 == r2)
  -- stress: shortest paths of a chain with edge lengths 100 / 50
  LayoutMetaDataService.ensureInitialized
  let (chain, root, ns) := chainGraph "stress" 4 3
  let chain := chain.modifyEdge ⟨1⟩ fun e => { e with props := e.props.set StressOptions.DESIRED_EDGE_LENGTH 50.0 }
  let fg ← importFGraph chain root
  let m := StressMajorization.init fg
  checkEq "init: apsp size" m.apsp.size ns.size
  checkFloat "apsp 0-1" ((m.apsp[0]!).get! 1) 100.0
  checkFloat "apsp 0-2" ((m.apsp[0]!).get! 2) 150.0
  checkFloat "apsp 0-3" ((m.apsp[0]!).get! 3) 250.0
  checkFloat "apsp 3-1" ((m.apsp[3]!).get! 1) 150.0
  checkFloat "apsp diagonal" ((m.apsp[2]!).get! 2) 0.0
  checkFloat "weight 0-1 = 1/100^2" ((m.w[0]!).get! 1) 0.0001
  checkFloat "weight 0-3 = 1/250^2" ((m.w[0]!).get! 3) (1.0 / 62500.0)
  -- Java `1.0 / (0 * 0)`: the (never read) diagonal weight is Infinity
  check "weight diagonal is Infinity" (((m.w[1]!).get! 1).isInf)
  check "dimension default XY" (m.dim == .xy)
  checkFloat "epsilon default" m.epsilon 0.001
  checkEq "iteration limit default" m.iterationLimit 2147483647
  -- a disconnected graph keeps Java's initial distance `Integer.MAX_VALUE` (finite) and a tiny weight
  let (g2, root2) := ElkGraphUtil.createGraph
  let (g2, a) := g2.createNode (some root2)
  let (g2, b) := g2.createNode (some root2)
  let (g2, c) := g2.createNode (some root2)
  let (g2, _) := ElkGraphUtil.createSimpleEdge g2 (.node a) (.node b)
  let fg2 ← importFGraph g2 root2
  let m2 := StressMajorization.init fg2
  checkFloat "disconnected: Integer.MAX_VALUE distance" ((m2.apsp[0]!).get! 2) 2147483647.0
  checkFloat "disconnected: weight 1 / MAX_VALUE^2" ((m2.w[0]!).get! 2) (1.0 / (2147483647.0 * 2147483647.0))
  let _ := c
  -- done criterion
  check "done: previous stress 0" (m.done 0 0.0 5.0)
  check "done: converged" (m.done 1 10.0 9.999999)
  check "done: not converged" (!m.done 1 10.0 5.0)
  check "done: iteration limit" ({ m with iterationLimit := 2 }.done 2 10.0 5.0)

/-! ### Layouts -/

/-- Eades model and stress dimension through stored properties, determinism and error cases. -/
def layoutTests : Suite := suite "force.layout" do
  -- determinism: the same seed gives bit-identical results, different seeds differ
  let (g, root, _) := chainGraph "org.eclipse.elk.force" 5 3
  let a ← layoutGraph g root
  let b ← layoutGraph g root
  check "force: same seed, same layout" (samePositions (positions a root) (positions b root))
  let (g4, root4, _) := chainGraph "org.eclipse.elk.force" 5 4
  let c ← layoutGraph g4 root4
  check "force: different seed, different layout" (!samePositions (positions a root) (positions c root))
  check "force: root has a size" ((a.node root).width > 0.0 && (a.node root).height > 0.0)
  -- `ForceOptions.PADDING` (Java default 50; the core default 12 before agent OPT)
  checkFloat "force: padded bounding box starts at the padding"
    ((positions a root).foldl (fun m (x, _) => fmin m x) Float.maxValue) 50.0 1e-9
  -- Eades selected through the stored property
  let eadesGraph := g.setNodeProp root ForceOptions.MODEL ForceModelStrategy.eades
  let e1 ← layoutGraph eadesGraph root
  let e2 ← layoutGraph eadesGraph root
  check "eades: deterministic" (samePositions (positions e1 root) (positions e2 root))
  check "eades: differs from Fruchterman-Reingold" (!samePositions (positions e1 root) (positions a root))
  check "eades: finite coordinates" ((positions e1 root).all fun (x, y) => !x.isNaN && !x.isInf && !y.isNaN && !y.isInf)
  -- eades with repulsive power (bend points) and an edge label
  let (g5, root5, ns5) := chainGraph "org.eclipse.elk.force" 3 5
  let g5 := g5.setNodeProp root5 ForceOptions.MODEL ForceModelStrategy.eades
  let g5 := g5.modifyEdge ⟨0⟩ fun e => { e with props := e.props.set ForceOptions.REPULSIVE_POWER 2 }
  let (g5, _) := g5.createLabel (some (.edge ⟨0⟩)) "lbl"
  let g5' ← layoutGraph g5 root5
  let sec := (g5'.edge ⟨0⟩).sections
  checkEq "eades: edge with repulsive power has a section" sec.size 1
  checkEq "eades: two bend points" (g5'.edgeSection sec[0]!).bendPoints.size 2
  let _ := ns5
  -- stress dimension X keeps the y coordinates of the initial (interactive) layout
  let (g6, root6, ns6) := chainGraph "org.eclipse.elk.stress" 4 3
  let g6 := g6.setNodeProp root6 StressOptions.INTERACTIVE true
  let g6 := g6.setNodeProp root6 StressOptions.DIMENSION Dimension.x
  let g6 := (ns6.zipIdx).foldl (fun g (n, i) => g.modifyNode n fun x =>
    { x with x := 20.0 * i.toFloat, y := 7.0 * (i % 2).toFloat }) g6
  let ys0 := ns6.map fun n => (g6.node n).y
  let g6' ← layoutGraph g6 root6
  let ys1 := ns6.map fun n => (g6'.node n).y
  -- the final y coordinates are shifted by a constant (padding - minimum)
  let shift := ys1[0]! - ys0[0]!
  check "stress X: y coordinates only shifted" ((ys0.zip ys1).all fun (y0, y1) => (y1 - y0 - shift).abs < 1e-9)
  let xs1 := ns6.map fun n => (g6'.node n).x
  check "stress X: x coordinates changed" (xs1[1]! - xs1[0]! != 20.0)
  -- stress dimension Y keeps the x coordinates
  let g7 := g6.setNodeProp root6 StressOptions.DIMENSION Dimension.y
  let g7' ← layoutGraph g7 root6
  let xs7 := ns6.map fun n => (g7'.node n).x
  let xs0 := ns6.map fun n => (g6.node n).x
  let shiftX := xs7[0]! - xs0[0]!
  check "stress Y: x coordinates only shifted" ((xs0.zip xs7).all fun (x0, x1) => (x1 - x0 - shiftX).abs < 1e-9)
  -- a fixed node does not move relative to the other fixed node
  let g8 := g6.setNodeProp root6 StressOptions.DIMENSION Dimension.xy
  let g8 := g8.setNodeProp ns6[0]! StressOptions.FIXED true
  let g8 := g8.setNodeProp ns6[3]! StressOptions.FIXED true
  let g8' ← layoutGraph g8 root6
  let dxFixed := (g8'.node ns6[3]!).x - (g8'.node ns6[0]!).x
  let dyFixed := (g8'.node ns6[3]!).y - (g8'.node ns6[0]!).y
  checkFloat "stress fixed: dx of the fixed nodes" dxFixed 60.0 1e-9
  checkFloat "stress fixed: dy of the fixed nodes" dyFixed 7.0 1e-9
  -- hyperedges are rejected by both algorithms
  for algo in #["org.eclipse.elk.force", "org.eclipse.elk.stress"] do
    let (h, hroot) := ElkGraphUtil.createGraph
    let h := h.setNodeProp hroot CoreOptions.ALGORITHM algo
    let (h, a1) := h.createNode (some hroot)
    let (h, a2) := h.createNode (some hroot)
    let (h, a3) := h.createNode (some hroot)
    let (h, _) := ElkGraphUtil.createHyperedge h #[.node a1] #[.node a2, .node a3]
    try
      let _ ← layoutGraph h hroot
      report s!"{algo}: hyperedge rejected" false
    catch e =>
      check s!"{algo}: hyperedge rejected" (has (toString e) "UnsupportedGraphException")
  -- an empty graph is a no-op
  let (e, eroot) := ElkGraphUtil.createGraph
  let e := e.setNodeProp eroot CoreOptions.ALGORITHM "org.eclipse.elk.force"
  let e' ← layoutGraph e eroot
  checkFloat "empty graph: width unchanged" (e'.node eroot).width 0.0

/-! ### Fruchterman-Reingold CSR / 2-row differential tests -/

/-- Minimal dense-matrix reference of `FruchtermanReingoldModel.layout` (using `initializeBase`
with dense `calcAdjacency` and `getConnection`, single-element scan order) to verify bit-for-bit
equivalence of the sparse CSR / chunked / two-row implementation on edge cases. -/
private def frDenseReference (g0 : FGraph) : IO FGraph := do
  let (_, g) ← (do
    let base ← AbstractForceModel.initializeBase
    let mut st := FruchtermanReingoldModel.initializeModel (← get)
    let particles := (← get).particleIds
    let n := particles.size
    let mut radii : Array Float := Array.mkEmpty n
    let mut priorities : Array Float := Array.mkEmpty n
    for p in particles do
      radii := radii.push ((← get).arena.particleRadius p)
      priorities := priorities.push (Float.ofInt (((← get).arena.particleProperties p).getD ForceOptions.PRIORITY 1))
    let gInit ← get
    let mut conns : Array (Array Float) := Array.mkEmpty n
    for j in [0:n] do
      let mut row : Array Float := Array.mkEmpty n
      for i in [0:n] do
        row := row.push (if i == j then 0.0 else Float.ofInt (gInit.getConnection particles[i]! particles[j]!))
      conns := conns.push row
    let refresh := gInit.edges.any fun e =>
      !(gInit.arena.edgeLabels[e.idx]!).isEmpty || !(gInit.arena.edgeBendpoints[e.idx]!).isEmpty
    let ident := ParticleIdentity.ofParticles particles
    let first := ident.first
    let repeats := ident.hasRepeats
    let mut px : Array Float := particles.map fun p => (gInit.arena.particlePosition p).x
    let mut py : Array Float := particles.map fun p => (gInit.arena.particlePosition p).y
    let mut random := base.random
    let mut dx : Array Float := Array.replicate n 0.0
    let mut dy : Array Float := Array.replicate n 0.0
    let writeBack (px py : Array Float) : FM Unit :=
      modify fun g => Id.run do
        let mut a := g.arena
        for i in [0:n] do a := a.setParticlePosition particles[i]! ⟨px[i]!, py[i]!⟩
        return { g with arena := a }
    while st.temperature > 0.0 do
      if refresh then
        writeBack px py
        AbstractForceModel.iterationDone
      st := { st with temperature := st.temperature - st.threshold }
      if refresh then
        let g' ← get
        px := particles.map fun p => (g'.arena.particlePosition p).x
        py := particles.map fun p => (g'.arena.particlePosition p).y
      let k := st.k
      let kk := k * k
      let kk0 := k * k * FR_ZERO_FACTOR
      let temp := st.temperature
      for v in [0:n] do
        let f := (first[v]!).toNat
        let mut ax := if f == v then 0.0 else dx[f]!
        let mut ay := if f == v then 0.0 else dy[f]!
        for u in [0:n] do
          if u == v || particles[u]! == particles[v]! then continue
          if px[u]! == px[v]! && py[u]! == py[v]! then
            let isBendP := match particles[u]!, particles[v]! with
              | .bend _, _ | _, .bend _ => true
              | _, _ => false
            if isBendP then
              writeBack px py
              random ← AbstractForceModel.avoidSamePosition random particles[u]! particles[v]!
              let pu := (← get).arena.particlePosition particles[u]!
              let pv := (← get).arena.particlePosition particles[v]!
              px := (px.set! u pu.x).set! v pv.x
              py := (py.set! u pu.y).set! v pv.y
            else
              let mut sep := !(px[u]! - px[v]! == 0.0 && py[u]! - py[v]! == 0.0)
              while !sep do
                let (nu', r1) := wiggle ⟨px[u]!, py[u]!⟩ random 1.0
                let (nv, r2) := wiggle ⟨px[v]!, py[v]!⟩ r1 1.0
                random := r2
                px := (px.set! u nu'.x).set! v nv.x
                py := (py.set! u nu'.y).set! v nv.y
                if !(nu'.x - nv.x == 0.0 && nu'.y - nv.y == 0.0) then sep := true
            if repeats then
              for j in ident.others u do
                px := px.set! j px[u]!
                py := py.set! j py[u]!
              for j in ident.others v do
                px := px.set! j px[v]!
                py := py.set! j py[v]!
          let ddx := px[v]! - px[u]!
          let ddy := py[v]! - py[u]!
          let length := Float.sqrt (ddx * ddx + ddy * ddy)
          if length == 0.0 then continue
          let d0 := length - radii[u]! - radii[v]!
          let d := if d0 > 0.0 then d0 else 0.0
          let repulsive := if d > 0.0 then kk / d else kk0
          let mut force := repulsive * priorities[u]!
          let conn := (conns[v]!)[u]!
          if conn > 0.0 then force := force - d * d / k * conn
          let s := force * temp / length
          ax := ax + ddx * s
          ay := ay + ddy * s
        dx := dx.set! f ax
        dy := dy.set! f ay
      for i in [0:n] do
        let b := (KVector.mk dx[i]! dy[i]!).bound (-base.dispBound) (-base.dispBound) base.dispBound base.dispBound
        px := px.set! i (px[i]! + b.x)
        py := py.set! i (py[i]! + b.y)
      if repeats then
        for grp in ident.groups do
          let f := grp[0]!
          let mut x := px[f]!
          let mut y := py[f]!
          for _ in [1:grp.size] do
            x := x + 0.0
            y := y + 0.0
          for j in grp do
            px := px.set! j x
            py := py.set! j y
    writeBack px py
    modify fun g =>
      { g with arena := particles.foldl (fun a p => a.setParticleDisplacement p {}) g.arena }
    AbstractForceModel.storeRandom random : FM Unit).run g0
  return g

/-- Bit-exact comparison of all particle positions and the random generator state of two `FGraph`s. -/
private def checkFrBitExact (label : String) (actual expected : FGraph) : TestM Unit := do
  let ps := actual.particleIds
  checkEq s!"{label}: particle count" ps.size expected.particleIds.size
  let mut diff := 0
  for p in ps do
    let a := actual.arena.particlePosition p
    let b := expected.arena.particlePosition p
    if a.x.toBits != b.x.toBits || a.y.toBits != b.y.toBits then
      diff := diff + 1
  checkEq s!"{label}: bit-exact particle positions" diff 0
  check s!"{label}: identical RNG state" (actual.random == expected.random)

/-- Differential tests of `FruchtermanReingoldModel.layout` (sparse CSR, chunked vector kernel,
two-row tiling) against the dense reference on self-loops, multi-edges, zero/negative priorities,
non-unit node priorities, coinciding coordinates, bend points, repeated cycle labels, and
subnormal/infinite coordinates. -/
def frKernelTests : Suite := suite "force.fr.kernel" do
  let runPair (label : String) (fg : FGraph) : TestM Unit := do
    let (_, actual) ← (FruchtermanReingoldModel.layout ProgressMonitor.null).run fg
    let expected ← frDenseReference fg
    checkFrBitExact label actual expected
  let mkBase (n : Nat) (iters : Int := 20) (interactive : Bool := false) : FGraph := Id.run do
    let mut a : FArena := {}
    let mut nodes : Array FNodeId := #[]
    for i in [0:n] do
      let (a', nid) := a.addNode
      a := { a' with
        nodeSize := a'.nodeSize.set! nid.idx ⟨30.0 + (i % 3).toFloat * 5.0, 25.0⟩
        nodePosition := a'.nodePosition.set! nid.idx ⟨(i * 17 % 11).toFloat, (i * 13 % 7).toFloat⟩ }
      nodes := nodes.push nid
    let props := (({} : PropertyMap).set ForceOptions.ITERATIONS iters).set ForceOptions.INTERACTIVE interactive
    return { arena := a, nodes, props, random := some (Random.ofInt 7) }
  let addEdge (g : FGraph) (u v : Nat) (prio : Int := 1) (repPower : Int := 0) : FGraph :=
    let (a, eid) := g.arena.addEdge
    let a := (a.setEdgeSource eid ⟨u⟩).setEdgeTarget eid ⟨v⟩
    let ep := (({} : PropertyMap).set ForceOptions.PRIORITY prio).set ForceOptions.REPULSIVE_POWER repPower
    let a := { a with edgeProperties := a.edgeProperties.set! eid.idx ep }
    { g with arena := a, edges := g.edges.push eid }
  -- 1. Sparse odd (n=25) and even (n=24) graphs with multi-edges, bidirectional edges, self-loops,
  --    zero/negative/cancelling priorities
  let mut g1 := mkBase 25
  g1 := addEdge g1 0 1 2
  g1 := addEdge g1 1 0 3
  g1 := addEdge g1 0 1 (-1)   -- net weight 4
  g1 := addEdge g1 0 0 5      -- self-loop (must not affect off-diagonal)
  g1 := addEdge g1 1 2 3
  g1 := addEdge g1 2 1 (-3)   -- cancels to 0 (must be omitted from CSR)
  g1 := addEdge g1 2 3 (-4)   -- negative (must be omitted from CSR)
  g1 := addEdge g1 3 4 0      -- zero priority
  g1 := addEdge g1 4 20 2
  g1 := addEdge g1 12 24 1
  runPair "sparse odd n=25 multi/neg/self-loop" g1
  let mut g1e := mkBase 24
  g1e := addEdge g1e 0 23 2
  g1e := addEdge g1e 10 11 3
  runPair "sparse even n=24" g1e
  -- 2. Non-unit node priorities (exercises `scanForcesU` / `scanChunkU` general priority path)
  let mut g2 := g1
  g2 := { g2 with arena := { g2.arena with
    nodeProperties := ((g2.arena.nodeProperties.set! 0 (({} : PropertyMap).set ForceOptions.PRIORITY 3))
      |>.set! 5 (({} : PropertyMap).set ForceOptions.PRIORITY 0))
      |>.set! 15 (({} : PropertyMap).set ForceOptions.PRIORITY (-2)) } }
  runPair "non-unit node priorities n=25" g2
  -- 3. Interactive coinciding coordinates: adjacent rows (vi, vi+1), connected & unconnected pairs,
  --    inside >=8 chunks (exercises 2-row fallback, scanChunkSlowU replay, stepPairNoCheck)
  let mut g3 := mkBase 25 (iters := 10) (interactive := true)
  g3 := addEdge g3 0 1 2
  g3 := addEdge g3 10 11 1
  g3 := addEdge g3 10 20 3
  -- place (0,1) connected pair, (10,11) adjacent pair, and (10,18) unconnected inside chunk at same pos
  let samePos : KVector := ⟨5.0, 5.0⟩
  g3 := { g3 with arena := { g3.arena with
    nodePosition := ((((g3.arena.nodePosition.set! 0 samePos).set! 1 samePos).set! 10 samePos)
      |>.set! 11 samePos).set! 18 samePos } }
  runPair "coinciding coords unit priority" g3
  -- Same coinciding coords with non-unit node priorities
  let g3p := { g3 with arena := { g3.arena with
    nodeProperties := g3.arena.nodeProperties.set! 2 (({} : PropertyMap).set ForceOptions.PRIORITY 4) } }
  runPair "coinciding coords non-unit priority" g3p
  -- 4. Bend points (`REPULSIVE_POWER`), edge labels, and repeated cycle edge/label (`repeats = true`)
  let (e4, r4) := ElkGraphUtil.createGraph
  let (e4, n0) := e4.createNode (some r4)
  let (e4, n1) := e4.createNode (some r4)
  let (e4, n2) := e4.createNode (some r4)
  let (e4, n3) := e4.createNode (some r4)
  let (e4, ab) := ElkGraphUtil.createSimpleEdge e4 (.node n0) (.node n1)
  let (e4, _) := e4.createLabel (some (.edge ab)) "ab"
  let (e4, bc) := ElkGraphUtil.createSimpleEdge e4 (.node n1) (.node n2)
  let (e4, _) := e4.createLabel (some (.edge bc)) "bc"
  let (e4, ca) := ElkGraphUtil.createSimpleEdge e4 (.node n2) (.node n0)
  let (e4, _) := e4.createLabel (some (.edge ca)) "ca"
  let (e4, cd) := ElkGraphUtil.createSimpleEdge e4 (.node n2) (.node n3)
  let e4 := e4.modifyEdge ab fun e => { e with props := (e.props.set ForceOptions.REPULSIVE_POWER 2).set ForceOptions.PRIORITY 2 }
  let e4 := e4.modifyEdge ca fun e => { e with props := (e.props.set ForceOptions.REPULSIVE_POWER 3).set ForceOptions.PRIORITY 1 }
  let e4 := e4.modifyEdge cd fun e => { e with props := (e.props.set ForceOptions.REPULSIVE_POWER 2).set ForceOptions.PRIORITY (-1) }
  let fg4 ← importFGraph e4 r4
  let comps4 := ComponentsProcessor.split { fg4 with props := fg4.props.set ForceOptions.ITERATIONS 15 }
  for (comp, idx) in comps4.zipIdx do
    runPair s!"cycle bendpoints + repeated labels comp {idx}" { comp with random := some (Random.ofInt 11) }
  -- 5. Underflow distance (length == 0.0) and infinite coordinates
  let mut g5 := mkBase 12 (iters := 5) (interactive := true)
  g5 := addEdge g5 0 1 1
  g5 := { g5 with arena := { g5.arena with
    nodePosition := (((g5.arena.nodePosition.set! 0 ⟨0.0, 0.0⟩).set! 1 ⟨1.0e-200, 0.0⟩)
      |>.set! 5 ⟨Float.posInf, Float.posInf⟩).set! 6 ⟨Float.posInf, Float.posInf⟩ } }
  runPair "underflow and infinite coordinates" g5

/-! ### Fixtures -/

/-- Names of the `<name>.json` fixtures (without `.expected.json`), sorted. -/
private def fixtureNames (dir : System.FilePath) : IO (Array String) := do
  let entries ← dir.readDir
  let names := entries.filterMap fun e =>
    if e.fileName.endsWith ".json" && !e.fileName.endsWith ".expected.json" then
      some (e.fileName.dropEnd ".json".length).toString
    else none
  return Elk.Core.Util.stableSortByKey names id

/-- Directory of the fixtures (`lake test` runs in the project root). -/
private def fixtureDir : System.FilePath := "tests/fixtures/force"

/-- Runs every fixture of `dir`: `Elk.Api.layoutJson` must reproduce `<name>.expected.json`, or, for
fixtures with a `<name>.error.txt`, fail with exactly that message. -/
private def runFixtures (dir : System.FilePath) (dumpDir : Option String) : TestM Unit := do
  let names ← fixtureNames dir
  check "fixtures found" (names.size >= 20)
  for name in names do
    let input ← IO.FS.readFile (dir / s!"{name}.json")
    let expectedPath := dir / s!"{name}.expected.json"
    let errorPath := dir / s!"{name}.error.txt"
    let result ← Elk.Api.layoutJson input "{}" (lenient := false) (pretty := true) (sortKeys := true)
    if ← errorPath.pathExists then
      match result with
      | .ok _ => report s!"{name}: layout fails" false "expected an error"
      | .error e =>
        -- the exception class prefix is the core's business (the validation reports
        -- `GraphValidationException`, elk-rs wraps it): compare the message only
        -- (`javaExceptionText` first: a `java.*` class wrapped by the JSON API keeps its message)
        let msg (t : String) : String := ((javaExceptionText t).dropWhile (· != ':')).drop 2 |>.toString
        checkEq s!"{name}: error message matches oracle" (msg e) (msg (← IO.FS.readFile errorPath))
    else if !(← expectedPath.pathExists) then
      report s!"{name}: expected output exists" false s!"missing {expectedPath}"
    else
      let expected ← IO.FS.readFile expectedPath
      match result with
      | .error e => report s!"{name}: layout" false e
      | .ok actual =>
        if let some d := dumpDir then
          IO.FS.createDirAll d
          IO.FS.writeFile (System.FilePath.mk d / s!"{name}.json") actual
        checkJson s!"{name}: matches oracle" actual expected (tol := ELK_RS_FIXTURE_TOL)

/-- `force.fixtures`: `Elk.Api.layoutJson` on every fixture must reproduce the oracle output. -/
def fixtureTests : Suite := suite "force.fixtures" do
  runFixtures fixtureDir (← IO.getEnv "ELK_FORCE_DUMP_DIR")

/-- Directory of the fixtures that need the enum options `MODEL` / `DIMENSION` to be parseable. -/
private def enumFixtureDir : System.FilePath := "tests/fixtures/force_enum"

/-- `force.fixtures.enum`: `elk.force.model` and `elk.stress.dimension` given as strings (constant
names and ordinals). The stock elk-rs registration has no parser for them, so the expected outputs
were first produced by a Rust harness that re-registered the two options with a strict parser; since
agent OPT the Lean registration parses them like ELK Java (`Enum.valueOf`, else the ordinal) and the
expected outputs are elk-lean results checked against ELK Java 0.12.0
(`tests/fixtures/opt_java_status.tsv`). -/
def enumFixtureTests : Suite := suite "force.fixtures.enum" do
  Elk.Api.ensureInitialized
  runFixtures enumFixtureDir none

/-- Directory of the fixtures with ELK Java 0.12.0 outputs (`<name>.java.json`, produced by the
random-parity pipeline's harness `ElkJavaBaseline`). -/
private def javaFixtureDir : System.FilePath := "tests/fixtures/force/java"

/-- `force.fixtures.java` (FEL): force and stress layouts whose edges are listed twice by
`ComponentsProcessor.split` (closing edges of cycles) — labels moved twice by `recombine`, repeated
label particles, doubled bend points of `REPULSIVE_POWER`, the Eades model's `avoidSamePosition` —
plus three random-parity inputs; the output must equal ELK Java's at tolerance 0. -/
def javaFixtureTests : Suite := suite "force.fixtures.java" do
  Elk.Api.ensureInitialized
  let entries ← javaFixtureDir.readDir
  let names := Elk.Core.Util.stableSortByKey (entries.filterMap fun e =>
    if e.fileName.endsWith ".json" && !e.fileName.endsWith ".java.json" then
      some (e.fileName.dropEnd ".json".length).toString
    else none) id
  check "java fixtures found" (names.size >= 10)
  for name in names do
    let input ← IO.FS.readFile (javaFixtureDir / s!"{name}.json")
    let expected ← IO.FS.readFile (javaFixtureDir / s!"{name}.java.json")
    match ← Elk.Api.layoutJson input "{}" (lenient := false) (pretty := true) (sortKeys := true) with
    | .error e => report s!"{name}: layout" false e
    | .ok actual => checkJson s!"{name}: layout equal to ELK Java" actual expected

def suites : Array Tests.Suite :=
  #[importTests, importerTests, metaTests, formulaTests, layoutTests, frKernelTests, fixtureTests,
    enumFixtureTests, javaFixtureTests]

end Tests.Force
