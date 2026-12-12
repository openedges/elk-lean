import Tests.Framework
import Tests.JsonCompare
import Tests.Core.ParallelIncludeChildren
import Elk.Api
/-! Test suites for the layout engine and the core providers (ported from elk-rs
`plugins/org.eclipse.elk.core/tests/all`): `recursive_graph_layout_engine_test.rs`,
`recursive_graph_layout_engine_integration_test.rs`, `fixed_layout_provider_test.rs`,
`issue_457_test.rs`, `issue_489_test.rs`, the not yet covered parts of
`layout_option_parse_test.rs`, plus the fixture-driven suite `core.engine.fixtures`
(`tests/fixtures/core/<name>.json` against the elk-rs oracle output `<name>.expected.json`).

Only the `fixed`, `random` and `box` providers exist; `org.eclipse.elk.layered` has no provider
yet, so tests that Rust runs with `layered` use `box` (or a compound-capable test algorithm
backed by the box provider, `test.engine.compound`) with a `TODO(phase4)` comment.

Skipped Rust tests: the `TestController` tests of
`recursive_graph_layout_engine_integration_test.rs` (no `TestController` in the Lean port) and
`util_misc_test.rs` (no `DefaultFactory`, `Maybe`, `Triple`, `Quadruple`, `WrappedException`).

Re-pinned fixtures (RJ1, ELK Java 0.12.0 / 0.12.2 as the reference): `box`, `box_nested_box`, `box_nested_fixed`, `box_GROUP_MIXED_false`, `box_GROUP_MIXED_true`, `boxgroup`, `fixed`, `fixed_hier` equal ELK Java 0.12.2 (`box_GROUP_MIXED_*` and `boxgroup` since GitHub issue #3, Java `PriorityQueue` binary heap order); `topdown_box` is an elk-lean output closer to Java (Java rejects `topdown.sizeApproximator` in JSON, so the input no longer sets it: elk-lean throws the same `IllegalStateException` since COV).
-/
namespace Tests.Core.Engine

open Tests Elk Elk.Graph Elk.Core Elk.Core.Math Elk.Core.Util Elk.Core.Options Elk.Core.Data

/-! ### Helpers -/

/-- Substring test. -/
private def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- `RecursiveGraphLayoutEngine::layout(root, monitor)` on the arena; returns the laid-out graph. -/
private def layoutRoot (g : ElkGraph) (root : NodeId) (monitor : ProgressMonitor := ProgressMonitor.null) :
    IO ElkGraph := do
  let (_, g) ← ElkM.run (RecursiveGraphLayoutEngine.layout root monitor) g
  return g

/-- Message of the exception thrown by the layout, `none` when it succeeds. -/
private def layoutError (g : ElkGraph) (root : NodeId) : IO (Option String) := do
  try
    let _ ← layoutRoot g root
    return none
  catch e => return some (toString e)

/-- `TestGraph::new()` / `create_graph(algorithm)`: root with two 10x10 children. The algorithm is
set on the root when given. Returns the graph, the root and the children. -/
private def twoChildGraph (algorithm : Option String) : ElkGraph × NodeId × NodeId × NodeId :=
  let (g, root) := ElkGraphUtil.createGraph
  let g := match algorithm with
    | some a => g.setNodeProp root CoreOptions.ALGORITHM a
    | none => g
  let (g, left) := g.createNode (some root)
  let (g, right) := g.createNode (some root)
  let g := g.modifyNode left (·.setSize ⟨10.0, 10.0⟩)
  let g := g.modifyNode right (·.setSize ⟨10.0, 10.0⟩)
  (g, root, left, right)

/-- Adds an 8x8 child to `parent`. -/
private def addGrandchild (g : ElkGraph) (parent : NodeId) : ElkGraph × NodeId :=
  let (g, gc) := g.createNode (some parent)
  (g.modifyNode gc (·.setSize ⟨8.0, 8.0⟩), gc)

/-- Id of a compound-capable test algorithm that is laid out by the box provider. -/
private def compoundId : String := "test.engine.compound"

/-- Registers `test.engine.compound`: supports `COMPOUND` (so that `INCLUDE_CHILDREN` takes
effect in the engine) and runs the `box` provider.
TODO(phase4): Rust uses `org.eclipse.elk.layered` for these tests. -/
private def registerCompound : IO Unit := do
  if (← LayoutMetaDataService.getAlgorithmData compoundId).isNone then
    let data : LayoutAlgorithmData := { id := compoundId, name := "Test Compound Box" }
    LayoutMetaDataService.registerAlgorithm (data.addSupportedFeature .compound)
  LayoutProvider.register compoundId (fun _ => BoxLayoutProvider.provider)

/-! ### `recursive_graph_layout_engine_test.rs` -/

/-- `recursive_graph_layout_engine_test.rs`. -/
def recursiveEngineTests : Suite := suite "core.engine.RecursiveGraphLayoutEngine" do
  Elk.Api.ensureInitialized
  -- test_unresolved_graph
  let (g, root, _, _) := twoChildGraph (some "org.eclipse.elk.box")
  let g ← layoutRoot g root (← ProgressMonitor.basic)
  check "test_unresolved_graph: width > 0" ((g.node root).width > 0.0)
  check "test_unresolved_graph: height > 0" ((g.node root).height > 0.0)
  -- test_resolved_graph
  let (g, root, _, _) := twoChildGraph none
  match ← LayoutMetaDataService.getAlgorithmData "org.eclipse.elk.box" with
  | none => report "test_resolved_graph: box algorithm data" false "missing"
  | some algorithm =>
    let g := g.setNodeProp root CoreOptions.RESOLVED_ALGORITHM algorithm.id
    let g ← layoutRoot g root (← ProgressMonitor.basic)
    check "test_resolved_graph: width > 0" ((g.node root).width > 0.0)
    check "test_resolved_graph: height > 0" ((g.node root).height > 0.0)
  -- test_unknown_algorithm_id (#[should_panic])
  let (g, root, _, _) := twoChildGraph (some "foo.Bar")
  match ← layoutError g root with
  | some msg =>
    check "test_unknown_algorithm_id: class" (msg.startsWith "org.eclipse.elk.core.UnsupportedConfigurationException: ")
    check "test_unknown_algorithm_id: names the algorithm" (has msg "Layout algorithm 'foo.Bar' not found for")
  | none => report "test_unknown_algorithm_id: throws" false "expected an exception"
  -- test_empty_algorithm_id: the default algorithm is resolved to layered.
  -- The layered provider runs the real pipeline; while P3 is unported the layout throws after the
  -- resolver ran (the state survives the exception because `ElkM` is a `StateRefT`).
  let (g, root, _, _) := twoChildGraph none
  let (msg, g) ← ElkM.run (do
    try
      RecursiveGraphLayoutEngine.layout root ProgressMonitor.null
      return (none : Option String)
    catch e => return some (toString e)) g
  checkEq "test_empty_algorithm_id: resolved algorithm" ((g.node root).props.get CoreOptions.RESOLVED_ALGORITHM)
    (some "org.eclipse.elk.layered")
  check "test_empty_algorithm_id: layered provider exists (Lean)"
    (msg.map (·.endsWith "is not available in this build.") != some true)
  -- (Lean) NO_LAYOUT: nothing is resolved or laid out, even for the default algorithm
  let (g, root, _, _) := twoChildGraph none
  let g := g.setNodeProp root CoreOptions.NO_LAYOUT true
  let g ← layoutRoot g root
  checkFloat "NO_LAYOUT keeps width" (g.node root).width 0.0
  checkNone "NO_LAYOUT does not resolve" ((g.node root).props.get CoreOptions.RESOLVED_ALGORITHM)
  -- Java's engine runs no validator: `validateGraph` / `validateOptions` are only read by the
  -- Eclipse `DiagramLayoutEngine`, an unconnected edge or an option below its lower bound reaches
  -- the algorithm (agent DIS; elk-rs and elk-lean before threw a GraphValidationException)
  let (g, root, _, _) := twoChildGraph (some "org.eclipse.elk.box")
  let (g, _) := g.createEdge (some root)
  let g := g.setNodeProp root CoreOptions.VALIDATE_GRAPH true
  checkEq "validateGraph is ignored by the engine (Java)" (← layoutError g root) none
  let (g, root, _, _) := twoChildGraph (some "org.eclipse.elk.box")
  let g := g.setNodeProp root CoreOptions.SPACING_NODE_NODE (-5.0)
  checkEq "option below its lower bound is not rejected (Java)" (← layoutError g root) none

/-! ### `recursive_graph_layout_engine_integration_test.rs` -/

/-- `recursive_graph_layout_engine_integration_test.rs`. The `TestController` tests
(`non_target_test_controller_does_not_install`, `target_test_controller_attempts_install`,
`target_test_controller_attempts_install_on_target_descendant`) are skipped: the Lean port has no
`TestController`. The hierarchy tests use `test.engine.compound` (box provider with the
`COMPOUND` feature) instead of `layered`. -/
def recursiveEngineIntegrationTests : Suite := suite "core.engine.RecursiveGraphLayoutEngine.integration" do
  Elk.Api.ensureInitialized
  registerCompound
  -- include_children_conflicts_with_topdown_layout (#[should_panic]), TODO(phase4): layered
  let (g, root, _, _) := twoChildGraph (some compoundId)
  let g := g.setNodeProp root CoreOptions.HIERARCHY_HANDLING HierarchyHandling.includeChildren
  let g := g.setNodeProp root CoreOptions.TOPDOWN_LAYOUT true
  checkEq "include_children_conflicts_with_topdown_layout" (← layoutError g root)
    (some "org.eclipse.elk.core.UnsupportedConfigurationException: Topdown layout cannot be used together with hierarchy handling.")
  -- include_children_inherits_hierarchy_handling_for_descendants, TODO(phase4): layered
  let (g, root, left, _) := twoChildGraph (some compoundId)
  let g := g.setNodeProp root CoreOptions.HIERARCHY_HANDLING HierarchyHandling.includeChildren
  let (g, _) := addGrandchild g left
  let g ← layoutRoot g root (← ProgressMonitor.basic)
  checkEqR "include_children_inherits_hierarchy_handling_for_descendants"
    ((g.node left).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.includeChildren)
  -- include_children_switching_algorithm_forces_separate_children, TODO(phase4): layered
  let (g, root, left, _) := twoChildGraph (some compoundId)
  let g := g.setNodeProp root CoreOptions.HIERARCHY_HANDLING HierarchyHandling.includeChildren
  let g := g.setNodeProp left CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let (g, _) := addGrandchild g left
  let g ← layoutRoot g root (← ProgressMonitor.basic)
  checkEqR "include_children_switching_algorithm_forces_separate_children"
    ((g.node left).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.separateChildren)
  -- hierarchy_handling_inherit_defaults_to_separate_children
  -- TODO(phase4): Rust uses layered for root and child; the child needs an algorithm of its own here
  -- because the default (layered) has no provider.
  let (g, root, left, _) := twoChildGraph (some "org.eclipse.elk.box")
  let g := g.setNodeProp left CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let (g, _) := addGrandchild g left
  let g ← layoutRoot g root (← ProgressMonitor.basic)
  checkEqR "hierarchy_handling_inherit_defaults_to_separate_children: root"
    ((g.node root).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.separateChildren)
  checkEqR "hierarchy_handling_inherit_defaults_to_separate_children: child"
    ((g.node left).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.separateChildren)
  -- include_children_nested_algorithm_switch_forces_separate_children, TODO(phase4): layered
  let (g, root, left, _) := twoChildGraph (some compoundId)
  let g := g.setNodeProp root CoreOptions.HIERARCHY_HANDLING HierarchyHandling.includeChildren
  let (g, grandchild) := addGrandchild g left
  let g := g.setNodeProp grandchild CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let g ← layoutRoot g root (← ProgressMonitor.basic)
  checkEqR "include_children_nested_algorithm_switch_forces_separate_children: child"
    ((g.node left).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.includeChildren)
  checkEqR "include_children_nested_algorithm_switch_forces_separate_children: grandchild"
    ((g.node grandchild).props.get CoreOptions.HIERARCHY_HANDLING) (some HierarchyHandling.separateChildren)

/-! ### `fixed_layout_provider_test.rs` -/

/-- `fixed_layout_provider_test.rs`. -/
def fixedLayoutProviderTests : Suite := suite "core.engine.FixedLayoutProvider" do
  Elk.Api.ensureInitialized
  -- fixed_layout_applies_positions_and_sizes
  let (g, root) := ElkGraphUtil.createGraph
  let (g, child) := g.createNode (some root)
  let g := g.modifyNode child fun n =>
    { n.setSize ⟨30.0, 40.0⟩ with props := n.props.set FixedLayouterOptions.POSITION (KVector.mk 10.0 20.0) }
  let (g, label) := g.createLabel (some (.node child))
  let g := g.modifyLabel label fun l =>
    { l.setSize ⟨5.0, 5.0⟩ with props := l.props.set FixedLayouterOptions.POSITION (KVector.mk 2.0 3.0) }
  let g := g.setNodeProp root FixedLayouterOptions.PADDING ({} : ElkPadding)
  let (_, g) ← ElkM.run (FixedLayoutProvider.layout root ProgressMonitor.null) g
  let c := g.node child
  checkFloat "child x" c.x 10.0 0.0
  checkFloat "child y" c.y 20.0 0.0
  let r := g.node root
  checkFloat "root x" r.x 0.0 0.0
  checkFloat "root y" r.y 0.0 0.0
  check "root width >= child right" (r.width >= c.x + c.width)
  check "root height >= child bottom" (r.height >= c.y + c.height)
  let l := g.label label
  checkFloat "label x" l.x 2.0 0.0
  checkFloat "label y" l.y 3.0 0.0

/-! ### `issue_457_test.rs`, `issue_489_test.rs`, `Issue1232Test.java` -/

/-- `issue_457_test.rs`, `issue_489_test.rs`, `Issue1232Test.java` (#1232). -/
def issueTests : Suite := suite "core.engine.issues" do
  Elk.Api.ensureInitialized
  -- issue_457_minimum_size_respected
  let minSize : Float := 60.0
  let (g, root) := ElkGraphUtil.createGraph
  let g := g.setNodeProp root CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let (g, node1) := g.createNode (some root)
  let (g, node2) := g.createNode (some root)
  let mut h := g
  for node in #[node1, node2] do
    h := h.setNodeProp node CoreOptions.ALGORITHM "org.eclipse.elk.box"
    h := h.setNodeProp node BoxLayouterOptions.NODE_SIZE_CONSTRAINTS SizeConstraint.minimumSizeSet
    h := h.setNodeProp node BoxLayouterOptions.NODE_SIZE_MINIMUM (KVector.mk minSize minSize)
    let (g', child) := h.createNode (some node)
    h := g'.modifyNode child (·.setSize ⟨5.0, 5.0⟩)
  let g ← layoutRoot h root
  for node in #[node1, node2] do
    checkFloat "issue_457: width" (g.node node).width minSize 1.0
    checkFloat "issue_457: height" (g.node node).height minSize 1.0
  -- issue_489_padding_and_min_size
  let padding : Float := 5.0
  let (g0, root) := ElkGraphUtil.createGraph
  let g0 := g0.setNodeProp root CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let (g0, node1) := g0.createNode (some root)
  let (g0, node2) := g0.createNode (some root)
  let mut k := g0
  for node in #[node1, node2] do
    k := k.setNodeProp node CoreOptions.ALGORITHM "org.eclipse.elk.box"
    k := k.setNodeProp node BoxLayouterOptions.PADDING (ElkPadding.ofAny padding)
    let (g', child) := k.createNode (some node)
    k := g'.modifyNode child (·.setSize ⟨20.0, 20.0⟩)
  let g ← layoutRoot k root
  for node in #[node1, node2] do
    let children := (g.node node).children
    checkEq "issue_489: one child" children.size 1
    if h : 0 < children.size then
      let child := g.node children[0]
      let parent := g.node node
      checkFloat "issue_489: child x" child.x padding 0.1
      checkFloat "issue_489: child y" child.y padding 0.1
      checkFloat "issue_489: child width" child.width (parent.width - 2.0 * padding) 0.1
      checkFloat "issue_489: child height" child.height (parent.height - 2.0 * padding) 0.1
  -- direct unit test of `postProcessInsideSelfLoops` (#1232): sections, labels and junction points
  let (gp, rootp) := ElkGraphUtil.createGraph
  let (gp, nodep) := gp.createNode (some rootp)
  let gp := gp.modifyNode nodep (·.setPosition ⟨25.0, 40.0⟩)
  let (gp, p1) := gp.createPort (some nodep)
  let (gp, p2) := gp.createPort (some nodep)
  let (gp, edgep) := ElkGraphUtil.createSimpleEdge gp (.port p1) (.port p2)
  let (gp, secp) := ElkGraphUtil.createEdgeSection gp edgep
  let gp := gp.modifySection secp fun s =>
    { s with startX := 1.0, startY := 2.0, endX := 3.0, endY := 4.0, bendPoints := #[⟨5.0, 6.0⟩] }
  let (gp, l1) := gp.createLabel (some (.edge edgep)) "a"
  let gp := gp.modifyLabel l1 (·.setPosition ⟨7.0, 8.0⟩)
  let (gp, l2) := gp.createLabel (some (.edge edgep)) "b"
  let gp := gp.modifyLabel l2 (·.setPosition ⟨9.0, 10.0⟩)
  let gp := gp.setEdgeProp edgep CoreOptions.JUNCTION_POINTS (#[⟨11.0, 12.0⟩] : KVectorChain)
  let (_, gp) ← ElkM.run (RecursiveGraphLayoutEngine.postProcessInsideSelfLoops #[edgep]) gp
  let sp := gp.edgeSection secp
  checkFloat "postProcessInsideSelfLoops: startX" sp.startX 26.0 0.0
  checkFloat "postProcessInsideSelfLoops: startY" sp.startY 42.0 0.0
  checkFloat "postProcessInsideSelfLoops: endX" sp.endX 28.0 0.0
  checkFloat "postProcessInsideSelfLoops: endY" sp.endY 44.0 0.0
  checkFloat "postProcessInsideSelfLoops: bendX" sp.bendPoints[0]!.x 30.0 0.0
  checkFloat "postProcessInsideSelfLoops: bendY" sp.bendPoints[0]!.y 46.0 0.0
  checkFloat "postProcessInsideSelfLoops: label1 x" (gp.label l1).x 32.0 0.0
  checkFloat "postProcessInsideSelfLoops: label1 y" (gp.label l1).y 48.0 0.0
  checkFloat "postProcessInsideSelfLoops: label2 x" (gp.label l2).x 34.0 0.0
  checkFloat "postProcessInsideSelfLoops: label2 y" (gp.label l2).y 50.0 0.0
  let jps := ((gp.edge edgep).props.get? CoreOptions.JUNCTION_POINTS).getD #[]
  checkEq "postProcessInsideSelfLoops: junction point count" jps.size 1
  checkFloat "postProcessInsideSelfLoops: jp x" jps[0]!.x 36.0 0.0
  checkFloat "postProcessInsideSelfLoops: jp y" jps[0]!.y 52.0 0.0
  -- Issue1232Test.testLabelMovesWithNodeWhenRootPaddingChanges (#1232)
  let layoutIssue1232 (rootPadding : Float) : IO (ElkGraph × NodeId) := do
    let (g, root) := ElkGraphUtil.createGraph
    let g := g.setNodeProp root CoreOptions.ALGORITHM "org.eclipse.elk.layered"
    let g := g.setNodeProp root CoreOptions.PADDING (ElkPadding.ofAny rootPadding)
    let (g, node) := g.createNode (some root)
    let g := g.setNodeProp node CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE true
    let (g, pa) := g.createPort (some node)
    let (g, pb) := g.createPort (some node)
    let (g, edge) := ElkGraphUtil.createSimpleEdge g (.port pa) (.port pb)
    let g := g.setEdgeProp edge CoreOptions.INSIDE_SELF_LOOPS_YO true
    let (g, label) := g.createLabel (some (.edge edge)) "1"
    let g := g.modifyLabel label (·.setSize ⟨7.0, 12.0⟩)
    let g ← layoutRoot g root
    return (g, node)
  let routeOf (g : ElkGraph) (edge : EdgeId) (node : NodeId) : TestM (Array Float) := do
    let secs := (g.edge edge).sections
    checkEq "issue_1232: self loop has one routed section" secs.size 1
    match secs[0]? with
    | none => return #[]
    | some sid =>
      let s := g.edgeSection sid
      let nd := g.node node
      let mut pts : Array Float := #[s.startX - nd.x, s.startY - nd.y]
      for bp in s.bendPoints do
        pts := pts.push (bp.x - nd.x)
        pts := pts.push (bp.y - nd.y)
      pts := pts.push (s.endX - nd.x)
      pts := pts.push (s.endY - nd.y)
      return pts
  let (gBase, baseNode) ← layoutIssue1232 12.0
  let (gMoved, movedNode) ← layoutIssue1232 60.0
  let baseNd := gBase.node baseNode
  let movedNd := gMoved.node movedNode
  check "issue_1232: root padding moves node" (movedNd.x > baseNd.x && movedNd.y > baseNd.y)
  checkFloat "issue_1232: width preserved" movedNd.width baseNd.width 1e-6
  checkFloat "issue_1232: height preserved" movedNd.height baseNd.height 1e-6
  let baseEdge := (gBase.port baseNd.ports[0]!).outgoingEdges[0]!
  let movedEdge := (gMoved.port movedNd.ports[0]!).outgoingEdges[0]!
  let baseRoute ← routeOf gBase baseEdge baseNode
  let movedRoute ← routeOf gMoved movedEdge movedNode
  checkEq "issue_1232: local route length preserved" movedRoute.size baseRoute.size
  for i in [0:min baseRoute.size movedRoute.size] do
    checkFloat s!"issue_1232: local route[{i}] preserved" movedRoute[i]! baseRoute[i]! 1e-6
  let baseLabel := gBase.label (gBase.edge baseEdge).labels[0]!
  let movedLabel := gMoved.label (gMoved.edge movedEdge).labels[0]!
  checkFloat "issue_1232: local label x preserved" (movedLabel.x - movedNd.x) (baseLabel.x - baseNd.x) 1e-6
  checkFloat "issue_1232: local label y preserved" (movedLabel.y - movedNd.y) (baseLabel.y - baseNd.y) 1e-6

/-! ### `layout_option_parse_test.rs` (parts not covered by `core.meta.parsing`) -/

private def optionBySuffix (suffix : String) : TestM LayoutOptionData := do
  match ← LayoutMetaDataService.getOptionDataBySuffix suffix with
  | some d => return d
  | none =>
    report s!"option '{suffix}' registered" false "missing"
    return { id := suffix }

/-- The value of the option parsed from `s`, decoded as `α`. -/
private def parsedAs {α : Type} [PropCodec α] (d : LayoutOptionData) (s : String) : Option α :=
  (d.parseValue s).bind PropCodec.dec

/-- `layout_option_parse_test.rs`. Covered elsewhere (`core.meta.parsing`, `core.util.IndividualSpacings`)
in other input forms; here the Rust inputs and the by-suffix option lookup are exercised. -/
def optionParseTests : Suite := suite "core.engine.LayoutOptionParse" do
  Elk.Api.ensureInitialized
  -- parse_object_options_kvector_and_chain
  let position ← optionBySuffix "position"
  checkEqR "kvector (1.5, 2.5)" (parsedAs position "(1.5, 2.5)" : Option KVector) (some (KVector.mk 1.5 2.5))
  let bendPoints ← optionBySuffix "bendPoints"
  match (parsedAs bendPoints "(1,2; 3,4)" : Option KVectorChain) with
  | some chain =>
    checkEq "chain size" chain.size 2
    checkEqR "chain 0" chain[0]! (KVector.mk 1.0 2.0)
    checkEqR "chain 1" chain[1]! (KVector.mk 3.0 4.0)
  | none => report "kvector chain (1,2; 3,4)" false "not parsed"
  -- parse_object_options_padding_and_margin
  let paddingOption ← optionBySuffix "nodeLabels.padding"
  checkEqR "padding" (parsedAs paddingOption "[top=1,left=2,bottom=3,right=4]" : Option ElkPadding)
    (some (ElkPadding.ofValues 1.0 4.0 3.0 2.0))
  let marginOption ← optionBySuffix "spacing.portsSurrounding"
  checkEqR "margin" (parsedAs marginOption "[top=5,left=6,bottom=7,right=8]" : Option ElkMargin)
    (some (ElkMargin.ofValues 5.0 8.0 7.0 6.0))
  -- parse_object_option_individual_spacings
  -- (Lean) `LayoutOptionData.parseValue` has no usable parser for `spacing.individual` (see
  -- `core.meta.parsing`); the string form is parsed by `IndividualSpacings.parse` against the registry.
  let individual ← optionBySuffix "spacing.individual"
  check "spacing.individual has a parser" individual.canParseValue
  match ← IndividualSpacings.parse "nodeNode:10;,;nodeLabels.padding:[top=1,left=2,bottom=3,right=4]" with
  | .error e => report "individual spacings parsed" false e
  | .ok spacings =>
    checkEqR "individual nodeNode" (spacings.props.get CoreOptions.SPACING_NODE_NODE) (some 10.0)
    checkEqR "individual nodeLabels.padding" (spacings.props.get CoreOptions.NODE_LABELS_PADDING)
      (some (ElkPadding.ofValues 1.0 4.0 3.0 2.0))
  -- parse_enum_and_enumset_options
  let direction ← optionBySuffix "elk.direction"
  checkEqR "direction DOWN" (parsedAs direction "DOWN" : Option Direction) (some Direction.down)
  checkEqR "direction ordinal 3" (parsedAs direction "3" : Option Direction) (some Direction.down)
  let nodeLabelsPlacement ← optionBySuffix "nodeLabels.placement"
  match (parsedAs nodeLabelsPlacement "[H_CENTER, V_TOP, INSIDE]" : Option (EnumSet NodeLabelPlacement)) with
  | some p =>
    check "nodeLabels.placement H_CENTER" (p.contains .hCenter)
    check "nodeLabels.placement V_TOP" (p.contains .vTop)
    check "nodeLabels.placement INSIDE" (p.contains .inside)
  | none => report "nodeLabels.placement parsed" false "not parsed"
  let portLabelsPlacement ← optionBySuffix "portLabels.placement"
  match (parsedAs portLabelsPlacement "[OUTSIDE, NEXT_TO_PORT_IF_POSSIBLE]" : Option (EnumSet PortLabelPlacement)) with
  | some p =>
    check "portLabels.placement OUTSIDE" (p.contains .outside)
    check "portLabels.placement NEXT_TO_PORT_IF_POSSIBLE" (p.contains .nextToPortIfPossible)
  | none => report "portLabels.placement parsed" false "not parsed"
  let edgeRouting ← optionBySuffix "edgeRouting"
  checkEqR "edgeRouting ORTHOGONAL" (parsedAs edgeRouting "ORTHOGONAL" : Option EdgeRouting) (some EdgeRouting.orthogonal)
  let shapeCoords ← optionBySuffix "json.shapeCoords"
  checkEqR "shapeCoords ROOT" (parsedAs shapeCoords "ROOT" : Option ShapeCoords) (some ShapeCoords.root)
  let edgeCoords ← optionBySuffix "json.edgeCoords"
  checkEqR "edgeCoords PARENT" (parsedAs edgeCoords "PARENT" : Option EdgeCoords) (some EdgeCoords.parent)
  let hierarchy ← optionBySuffix "hierarchyHandling"
  checkEqR "hierarchyHandling INCLUDE_CHILDREN" (parsedAs hierarchy "INCLUDE_CHILDREN" : Option HierarchyHandling)
    (some HierarchyHandling.includeChildren)
  let contentAlignment ← optionBySuffix "contentAlignment"
  match (parsedAs contentAlignment "[V_BOTTOM, H_RIGHT]" : Option (EnumSet ContentAlignment)) with
  | some a =>
    check "contentAlignment V_BOTTOM" (a.contains .vBottom)
    check "contentAlignment H_RIGHT" (a.contains .hRight)
  | none => report "contentAlignment parsed" false "not parsed"

/-! ### Fixtures: elk-rs oracle output -/

/-- Fixture input names (`<name>.json` without the `.expected.json` files), sorted. -/
private def fixtureNames (dir : System.FilePath) : IO (Array String) := do
  let entries ← System.FilePath.readDir dir
  let names := entries.filterMap fun e =>
    if e.fileName.endsWith ".json" && !e.fileName.endsWith ".expected.json" then
      some (e.fileName.dropEnd ".json".length).toString
    else none
  return Elk.Core.Util.stableSortByKey names id

/-- Directory of the fixtures (`lake test` runs in the project root). -/
private def fixtureDir : System.FilePath := "tests/fixtures/core"

/-- Fixtures whose oracle output needs `org.eclipse.elk.layered` (a nested node without an
algorithm falls back to the default algorithm): skipped while the layered pipeline is incomplete.
`box`: node `n4` has a child and no `elk.algorithm`. -/
private def layeredFixtures : Array String := #[]

/-- `core.engine.fixtures`: `Elk.Api.layoutJson` on every `tests/fixtures/core/<name>.json` must
reproduce `<name>.expected.json` (the elk-rs oracle output) byte-for-byte. The directory is
enumerated at run time, so new fixtures are picked up automatically. -/
def fixtureTests : Suite := suite "core.engine.fixtures" do
  let names ← fixtureNames fixtureDir
  check "fixtures found" (names.size > 0)
  for name in names do
    let input ← IO.FS.readFile (fixtureDir / s!"{name}.json")
    let expectedPath := fixtureDir / s!"{name}.expected.json"
    if !(← expectedPath.pathExists) then
      report s!"{name}: expected output exists" false s!"missing {expectedPath}"
    else
      let expected ← IO.FS.readFile expectedPath
      match ← Elk.Api.layoutJson input "{}" (lenient := false) (pretty := true) (sortKeys := true) with
      | .error e =>
        -- TODO(phase4): remove the entry once the layered pipeline is complete (P3 pending).
        if layeredFixtures.contains name && has e "is not ported yet" then
          IO.println s!"SKIP core.engine.fixtures / {name}: needs the complete layered pipeline"
        else
          report s!"{name}: layout" false e
      | .ok actual => checkJson s!"{name}: matches oracle" actual expected (tol := ELK_RS_FIXTURE_TOL)

/-- GitHub issue #3 regression tests (ELK Java 0.12.2 exact tol 0): `GROUP_MIXED` Java binary heap
order, leading/trailing spaces in double option strings, `Math.signum(0.0) == 0.0` in
`determineJunctionPoints`, `float` rounding of `BoxLayoutProvider` spacing, and Java sum grouping
in `RandomLayoutProvider` and `ElkUtil.resizeNode`. -/
def issue3JavaParityTests : Suite := suite "core.engine.issue3" do
  let cases : Array (String × String × String) := #[
    ("GROUP_MIXED equal areas heap order",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"box.packingMode\":\"GROUP_MIXED\"},\"children\":[{\"id\":\"a\",\"width\":30,\"height\":30},{\"id\":\"b\",\"width\":30,\"height\":30},{\"id\":\"c\",\"width\":20,\"height\":120},{\"id\":\"d\",\"width\":10,\"height\":30}]}",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"box.packingMode\":\"GROUP_MIXED\"},\"children\":[{\"id\":\"a\",\"width\":30.0,\"height\":30.0,\"x\":50.0,\"y\":15.0},{\"id\":\"b\",\"width\":30.0,\"height\":30.0,\"x\":50.0,\"y\":105.0},{\"id\":\"c\",\"width\":20.0,\"height\":120.0,\"x\":15.0,\"y\":15.0},{\"id\":\"d\",\"width\":10.0,\"height\":30.0,\"x\":50.0,\"y\":60.0}],\"x\":0.0,\"y\":0.0,\"width\":95.0,\"height\":150.0}"),
    ("double option with leading blank",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"spacing.nodeNode\":\" 50\"},\"children\":[{\"id\":\"a\",\"width\":10,\"height\":10},{\"id\":\"b\",\"width\":10,\"height\":10}]}",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"spacing.nodeNode\":\" 50\"},\"children\":[{\"id\":\"a\",\"width\":10.0,\"height\":10.0,\"x\":15.0,\"y\":15.0},{\"id\":\"b\",\"width\":10.0,\"height\":10.0,\"x\":15.0,\"y\":75.0}],\"x\":0.0,\"y\":0.0,\"width\":40.0,\"height\":100.0}"),
    ("determineJunctionPoints signum of zero",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"fixed\",\"edgeRouting\":\"ORTHOGONAL\"},\"children\":[{\"id\":\"a\",\"x\":10,\"y\":10,\"width\":15,\"height\":10,\"layoutOptions\":{\"position\":\"(10,10)\"},\"ports\":[{\"id\":\"p\",\"x\":10,\"y\":10,\"width\":15,\"height\":10,\"layoutOptions\":{\"position\":\"(10,10)\"}},{\"id\":\"q\",\"x\":10,\"y\":10,\"width\":10,\"height\":10,\"layoutOptions\":{\"position\":\"(10,10)\"}}]}],\"edges\":[{\"id\":\"e0\",\"sources\":[\"q\"],\"targets\":[\"p\"],\"sections\":[{\"id\":\"s0\",\"startPoint\":{\"x\":10,\"y\":-15},\"bendPoints\":[{\"x\":10,\"y\":10},{\"x\":-15,\"y\":10}],\"endPoint\":{\"x\":10,\"y\":-15}}]},{\"id\":\"e1\",\"sources\":[\"p\"],\"targets\":[\"a\"],\"sections\":[{\"id\":\"s1\",\"startPoint\":{\"x\":-15,\"y\":10},\"bendPoints\":[{\"x\":-15,\"y\":10}],\"endPoint\":{\"x\":10,\"y\":-15}}]}]}",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"fixed\",\"edgeRouting\":\"ORTHOGONAL\"},\"children\":[{\"id\":\"a\",\"x\":10.0,\"y\":10.0,\"width\":15.0,\"height\":10.0,\"layoutOptions\":{\"position\":\"(10,10)\"},\"ports\":[{\"id\":\"p\",\"x\":10.0,\"y\":10.0,\"width\":15.0,\"height\":10.0,\"layoutOptions\":{\"position\":\"(10,10)\"}},{\"id\":\"q\",\"x\":10.0,\"y\":10.0,\"width\":10.0,\"height\":10.0,\"layoutOptions\":{\"position\":\"(10,10)\"}}]}],\"edges\":[{\"id\":\"e0\",\"sources\":[\"q\"],\"targets\":[\"p\"],\"sections\":[{\"id\":\"s0\",\"startPoint\":{\"x\":10.0,\"y\":-15.0},\"bendPoints\":[{\"x\":10.0,\"y\":10.0},{\"x\":-15.0,\"y\":10.0}],\"endPoint\":{\"x\":10.0,\"y\":-15.0},\"incomingShape\":\"q\",\"outgoingShape\":\"p\"}],\"junctionPoints\":[{\"x\":-15.0,\"y\":10.0}],\"container\":\"g\"},{\"id\":\"e1\",\"sources\":[\"p\"],\"targets\":[\"a\"],\"sections\":[{\"id\":\"s1\",\"startPoint\":{\"x\":-15.0,\"y\":10.0},\"bendPoints\":[{\"x\":-15.0,\"y\":10.0}],\"endPoint\":{\"x\":10.0,\"y\":-15.0},\"incomingShape\":\"p\",\"outgoingShape\":\"a\"}],\"container\":\"g\"}],\"x\":0.0,\"y\":0.0,\"width\":65.0,\"height\":60.0}"),
    ("box spacing rounded to float",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"spacing.nodeNode\":\"33.3\",\"padding\":\"[top=0,left=0,bottom=0,right=0]\"},\"children\":[{\"id\":\"a\",\"width\":20,\"height\":10},{\"id\":\"b\",\"width\":15,\"height\":10}]}",
     "{\"id\":\"g\",\"layoutOptions\":{\"algorithm\":\"box\",\"spacing.nodeNode\":\"33.3\",\"padding\":\"[top=0,left=0,bottom=0,right=0]\"},\"children\":[{\"id\":\"a\",\"width\":20.0,\"height\":10.0,\"x\":15.0,\"y\":58.29999923706055},{\"id\":\"b\",\"width\":15.0,\"height\":10.0,\"x\":15.0,\"y\":15.0}],\"x\":0.0,\"y\":0.0,\"width\":50.0,\"height\":83.29999923706055}"),
    ("random totalWidth sum order",
     "{\"id\":\"A\",\"layoutOptions\":{\"algorithm\":\"random\",\"aspectRatio\":\"1\",\"spacing.nodeNode\":\"1\",\"randomSeed\":\"2\"},\"children\":[{\"id\":\"a\",\"width\":1.5,\"height\":3}]}",
     "{\"id\":\"A\",\"layoutOptions\":{\"algorithm\":\"random\",\"aspectRatio\":\"1\",\"spacing.nodeNode\":\"1\",\"randomSeed\":\"2\"},\"children\":[{\"id\":\"a\",\"width\":1.5,\"height\":3.0,\"x\":15.767345843004678,\"y\":15.0}],\"x\":0.0,\"y\":0.0,\"width\":62.54950975679639,\"height\":63.0}"),
    ("ElkUtil resizeNode port sum order",
     "{\"id\":\"B\",\"layoutOptions\":{\"algorithm\":\"box\"},\"children\":[{\"id\":\"a\",\"width\":1,\"height\":1,\"layoutOptions\":{\"nodeSize.constraints\":\"[PORTS]\"},\"ports\":[{\"id\":\"p\",\"width\":1,\"height\":1,\"layoutOptions\":{\"port.side\":\"NORTH\"}},{\"id\":\"q\",\"width\":0.006344486078641381,\"height\":1,\"layoutOptions\":{\"port.side\":\"NORTH\"}}]}]}",
     "{\"id\":\"B\",\"layoutOptions\":{\"algorithm\":\"box\"},\"children\":[{\"id\":\"a\",\"width\":7.006344486078641,\"height\":2.0,\"layoutOptions\":{\"nodeSize.constraints\":\"[PORTS]\"},\"ports\":[{\"id\":\"p\",\"width\":1.0,\"height\":1.0,\"layoutOptions\":{\"port.side\":\"NORTH\"},\"x\":0.0,\"y\":0.0},{\"id\":\"q\",\"width\":0.006344486078641381,\"height\":1.0,\"layoutOptions\":{\"port.side\":\"NORTH\"},\"x\":0.0,\"y\":0.0}],\"x\":15.0,\"y\":15.0}],\"x\":0.0,\"y\":0.0,\"width\":37.00634448607864,\"height\":32.0}")]
  for (label, input, expected) in cases do
    match ← Elk.Api.layoutJson input "{}" (pretty := false) (sortKeys := true) with
    | .ok actual => checkJson s!"issue #3 ({label}): equals ELK Java (tol 0)" actual expected (tol := 0.0)
    | .error e => report s!"issue #3 ({label}): layout expected" false e

/-- GitHub issue #5 regression test (ELK Java 0.12.2 exact tol 0): `determineJunctionPoints` reads
the edges of a port through `allIncidentEdges(ElkConnectableShape)`, incoming edges first, so with
`fixed` and orthogonal routing the junction points of `e1` are `(10,0)` (from the incoming `e2`)
before `(10,10)` (from the outgoing `e3`). -/
def issue5JavaParityTests : Suite := suite "core.engine.issue5" do
  let input := "{\"id\":\"root\",\"layoutOptions\":{\"org.eclipse.elk.algorithm\":\"org.eclipse.elk.fixed\",\"org.eclipse.elk.edgeRouting\":\"ORTHOGONAL\"},\"children\":[{\"id\":\"A\",\"x\":-10,\"y\":-5,\"width\":10,\"height\":10,\"ports\":[{\"id\":\"P\",\"x\":10,\"y\":5,\"width\":0,\"height\":0}]},{\"id\":\"B\",\"x\":20,\"y\":5,\"width\":10,\"height\":10},{\"id\":\"C\",\"x\":5,\"y\":-20,\"width\":10,\"height\":10},{\"id\":\"D\",\"x\":5,\"y\":20,\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"e1\",\"sources\":[\"P\"],\"targets\":[\"B\"],\"sections\":[{\"id\":\"s1\",\"startPoint\":{\"x\":0,\"y\":0},\"bendPoints\":[{\"x\":10,\"y\":0},{\"x\":10,\"y\":10}],\"endPoint\":{\"x\":20,\"y\":10}}]},{\"id\":\"e2\",\"sources\":[\"C\"],\"targets\":[\"P\"],\"sections\":[{\"id\":\"s2\",\"startPoint\":{\"x\":0,\"y\":0},\"bendPoints\":[{\"x\":10,\"y\":0}],\"endPoint\":{\"x\":10,\"y\":-10}}]},{\"id\":\"e3\",\"sources\":[\"P\"],\"targets\":[\"D\"],\"sections\":[{\"id\":\"s3\",\"startPoint\":{\"x\":0,\"y\":0},\"bendPoints\":[{\"x\":10,\"y\":0}],\"endPoint\":{\"x\":10,\"y\":20}}]}]}"
  let expected := "{\"id\":\"root\",\"layoutOptions\":{\"org.eclipse.elk.algorithm\":\"org.eclipse.elk.fixed\",\"org.eclipse.elk.edgeRouting\":\"ORTHOGONAL\"},\"children\":[{\"id\":\"A\",\"x\":-10.0,\"y\":-5.0,\"width\":10.0,\"height\":10.0,\"ports\":[{\"id\":\"P\",\"x\":10.0,\"y\":5.0,\"width\":0.0,\"height\":0.0}]},{\"id\":\"B\",\"x\":20.0,\"y\":5.0,\"width\":10.0,\"height\":10.0},{\"id\":\"C\",\"x\":5.0,\"y\":-20.0,\"width\":10.0,\"height\":10.0},{\"id\":\"D\",\"x\":5.0,\"y\":20.0,\"width\":10.0,\"height\":10.0}],\"edges\":[{\"id\":\"e1\",\"sources\":[\"P\"],\"targets\":[\"B\"],\"sections\":[{\"id\":\"s1\",\"startPoint\":{\"x\":0.0,\"y\":0.0},\"bendPoints\":[{\"x\":10.0,\"y\":0.0},{\"x\":10.0,\"y\":10.0}],\"endPoint\":{\"x\":20.0,\"y\":10.0},\"incomingShape\":\"P\",\"outgoingShape\":\"B\"}],\"junctionPoints\":[{\"x\":10.0,\"y\":0.0},{\"x\":10.0,\"y\":10.0}],\"container\":\"root\"},{\"id\":\"e2\",\"sources\":[\"C\"],\"targets\":[\"P\"],\"sections\":[{\"id\":\"s2\",\"startPoint\":{\"x\":0.0,\"y\":0.0},\"bendPoints\":[{\"x\":10.0,\"y\":0.0}],\"endPoint\":{\"x\":10.0,\"y\":-10.0},\"incomingShape\":\"C\",\"outgoingShape\":\"P\"}],\"container\":\"root\"},{\"id\":\"e3\",\"sources\":[\"P\"],\"targets\":[\"D\"],\"sections\":[{\"id\":\"s3\",\"startPoint\":{\"x\":0.0,\"y\":0.0},\"bendPoints\":[{\"x\":10.0,\"y\":0.0}],\"endPoint\":{\"x\":10.0,\"y\":20.0},\"incomingShape\":\"P\",\"outgoingShape\":\"D\"}],\"junctionPoints\":[{\"x\":10.0,\"y\":0.0}],\"container\":\"root\"}],\"x\":0.0,\"y\":0.0,\"width\":60.0,\"height\":60.0}"
  match ← Elk.Api.layoutJson input "{}" (pretty := false) (sortKeys := true) with
  | .ok actual => checkJson "issue #5 (fixed junction point order): equals ELK Java (tol 0)" actual expected (tol := 0.0)
  | .error e => report "issue #5 (fixed junction point order): layout expected" false e

def suites : Array Tests.Suite :=
  #[recursiveEngineTests, recursiveEngineIntegrationTests, fixedLayoutProviderTests, issueTests,
    optionParseTests, fixtureTests, issue3JavaParityTests,
    issue5JavaParityTests] ++ Tests.Core.ParallelIncludeChildren.suites

end Tests.Core.Engine
