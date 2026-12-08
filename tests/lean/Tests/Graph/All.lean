import Tests.Framework
import Elk.Graph
/-! Test suites for `org.eclipse.elk.graph` (ported from elk-rs `plugins/org.eclipse.elk.graph/tests`):
`elk_graph_util_test.rs`, `graph_identifier_generator_test.rs`. -/
namespace Tests.Graph

open Tests Elk.Graph

/-- `create_edge_without_containment`. -/
private def edgeWithoutContainment (g : ElkGraph) (source target : Option ConnectableId) : ElkGraph × EdgeId :=
  let (g, e) := ElkGraphUtil.createEdge g none
  let g := match source with
    | some s => g.addEdgeSource e s
    | none => g
  let g := match target with
    | some t => g.addEdgeTarget e t
    | none => g
  (g, e)

def elkGraphUtilTests : Suite := suite "graph.ElkGraphUtil" do
  -- test_connectable_shape_to_node
  let (g, node) := ElkGraphUtil.createGraph
  checkEq "shape->node (node)" ((ElkGraphUtil.connectableShapeToNode g (.node node)).map (·.idx)) (some node.idx)
  let (g, port) := ElkGraphUtil.createPort g (some node)
  checkEq "shape->node (port)" ((ElkGraphUtil.connectableShapeToNode g (.port port)).map (·.idx)) (some node.idx)

  -- test_connectable_shape_to_port
  let (g0, n0) := ElkGraphUtil.createGraph
  checkNone "shape->port (node)" (ElkGraphUtil.connectableShapeToPort (.node n0))
  let (g0, parent) := ElkGraphUtil.createNode g0 none
  let (_, p0) := ElkGraphUtil.createPort g0 (some parent)
  checkEq "shape->port (port)" ((ElkGraphUtil.connectableShapeToPort (.port p0)).map (·.idx)) (some p0.idx)

  -- test_find_best_edge_containment
  let (g, graph1) := ElkGraphUtil.createGraph
  let (g, node1) := ElkGraphUtil.createNode g (some graph1)
  let (g, node2) := ElkGraphUtil.createNode g (some graph1)
  let (g, node3) := ElkGraphUtil.createNode g (some graph1)
  let (g, node3_1) := ElkGraphUtil.createNode g (some node3)
  let (g, node3_1_1) := ElkGraphUtil.createNode g (some node3_1)
  let (g, node4) := ElkGraphUtil.createNode g (some graph1)
  let (g, node4_1) := ElkGraphUtil.createNode g (some node4)
  let (g, graph2) := ElkGraphUtil.createNode g none
  let (g, nodeA) := ElkGraphUtil.createNode g (some graph2)

  let contain (g : ElkGraph) (s t : Option NodeId) : Option Nat :=
    let (g, e) := edgeWithoutContainment g (s.map .node) (t.map .node)
    (ElkGraphUtil.findBestEdgeContainment g e).map (·.idx)
  checkEq "same level edge" (contain g (some node1) (some node2)) (some graph1.idx)
  checkEq "self loop edge" (contain g (some node1) (some node1)) (some graph1.idx)
  checkEq "down level edge" (contain g (some node1) (some node3_1)) (some graph1.idx)
  checkEq "up level edge" (contain g (some node3_1) (some node2)) (some graph1.idx)
  checkEq "to child edge" (contain g (some node3) (some node3_1)) (some node3.idx)
  checkEq "to parent edge" (contain g (some node3_1) (some node3)) (some node3.idx)
  checkEq "to grand child edge" (contain g (some node3) (some node3_1_1)) (some node3.idx)
  checkEq "to grand parent edge" (contain g (some node3_1_1) (some node3)) (some node3.idx)
  checkEq "cross hierarchy edge" (contain g (some node3_1) (some node4_1)) (some graph1.idx)
  checkEq "cross graph edge" (contain g (some node1) (some nodeA)) none
  checkEq "source missing edge" (contain g none (some node2)) (some graph1.idx)
  checkEq "target missing edge" (contain g (some node2) none) (some graph1.idx)

  -- test_find_best_edge_containment_with_unconnected_edge
  -- (Rust panics with "edge must have at least one source or target"; Lean returns `none`.)
  let (g, e) := ElkGraphUtil.createEdge g none
  checkNone "unconnected edge has no containment" (ElkGraphUtil.findBestEdgeContainment g e)

private def nodeIdentifier (g : ElkGraph) (n : NodeId) : Option String := (g.node n).identifier

def graphIdentifierGeneratorTests : Suite := suite "graph.GraphIdentifierGenerator" do
  -- generates_missing_identifiers
  let (g, root) := ElkGraphUtil.createGraph
  let (g, child) := ElkGraphUtil.createNode g (some root)
  let (g, port) := ElkGraphUtil.createPort g (some child)
  let (g, edge) := ElkGraphUtil.createEdge g (some root)
  let g := g.addEdgeSource edge (.node child)
  let g := g.addEdgeTarget edge (.port port)
  let (g, label) := ElkGraphUtil.createLabel g (some (.node child))
  let (g, section_) := g.createSection (some edge)
  match (GraphIdentifierGenerator.forGraph g root).assertExists.execute with
  | .error msg => check s!"generate: unexpected error {msg}" false
  | .ok g =>
    checkEq "root id" (nodeIdentifier g root) (some "G1")
    check "child id starts with N" ((nodeIdentifier g child).any (·.startsWith "N"))
    check "port id starts with P" (((g.port port).identifier).any (·.startsWith "P"))
    check "edge id starts with E" (((g.edge edge).identifier).any (·.startsWith "E"))
    check "label id starts with L" (((g.label label).identifier).any (·.startsWith "L"))
    check "section id starts with ES" (((g.edgeSection section_).identifier).any (·.startsWith "ES"))

  -- validates_identifier_characters
  let (g, root) := ElkGraphUtil.createGraph
  let (g, child) := ElkGraphUtil.createNode g (some root)
  let (g, section_) := g.createSection none
  let g := g.modifyNode child fun n => { n with identifier := some "a b" }
  let g := g.modifySection section_ fun s => { s with identifier := some "1bad" }
  let (g, edge) := ElkGraphUtil.createEdge g (some root)
  let g := g.setSectionParent section_ (some edge)
  match (GraphIdentifierGenerator.forGraph g root).assertValid.execute with
  | .error msg => check s!"validate: unexpected error {msg}" false
  | .ok g =>
    checkEq "validated node id" (nodeIdentifier g child) (some "a_b")
    checkEq "validated section id" ((g.edgeSection section_).identifier) (some "_bad")

  -- ensures_unique_identifiers
  let (g, root) := ElkGraphUtil.createGraph
  let (g, node1) := ElkGraphUtil.createNode g (some root)
  let (g, node2) := ElkGraphUtil.createNode g (some root)
  let g := g.modifyNode node1 fun n => { n with identifier := some "dup" }
  let g := g.modifyNode node2 fun n => { n with identifier := some "dup" }
  match (GraphIdentifierGenerator.forGraph g root).assertUnique.execute with
  | .error msg => check s!"unique: unexpected error {msg}" false
  | .ok g =>
    let id1 := (nodeIdentifier g node1).getD ""
    let id2 := (nodeIdentifier g node2).getD ""
    checkEq "first duplicate kept" id1 "dup"
    check "second duplicate renamed" (id2.startsWith "dup_g")
    check "ids differ" (id1 != id2)
    checkEq "suffix is four digits" id2.length 9

/-- `ElkEnum.ofJavaString?` / `EnumSet.parse?` against ELK Java 0.12.2's `LayoutOptionData.parseValue`
of an ENUM / ENUMSET option over `GraphFeature` (JDK 21): the exact constant name or an
`Integer.parseInt` ordinal (Unicode digits, `+3`, `-0`), no case folding or trimming; the set splits
on `[\\[\\]\\s,]+` and skips components blank after `trim()`. -/
def enumJavaStringTests : Tests.Suite := Tests.suite "graph.enum.javaString" do
  let cases : Array (String × String × String) := #[
    ("SELF_LOOPS", "SELF_LOOPS", "[SELF_LOOPS]"),
    ("selfLoops", "null", "null"),
    (" self-loops\x09", "null", "null"),
    ("SELFLOOPS", "null", "null"),
    ("Self_Loops_", "null", "null"),
    ("_SELF_LOOPS", "null", "null"),
    ("3", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("03", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("0_3", "null", "null"),
    ("_3", "null", "null"),
    ("3_", "null", "null"),
    ("1__2", "null", "null"),
    (" 7 ", "null", "[DISCONNECTED]"),
    ("7", "DISCONNECTED", "[DISCONNECTED]"),
    ("8", "null", "null"),
    ("-1", "null", "null"),
    ("+3", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("-0", "SELF_LOOPS", "[SELF_LOOPS]"),
    ("\u0663", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("\uff13", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("", "null", "[]"),
    ("  ", "null", "[]"),
    ("-", "null", "null"),
    ("\u00e9", "null", "null"),
    ("selfLoops\u00e9", "null", "null"),
    ("self loops", "null", "null"),
    ("PORTS", "PORTS", "[PORTS]"),
    ("ports2", "null", "null"),
    ("INSIDE_SELF_LOOPS", "INSIDE_SELF_LOOPS", "[INSIDE_SELF_LOOPS]"),
    ("insideSelfLoops", "null", "null"),
    ("EDGE_LABELS", "EDGE_LABELS", "[EDGE_LABELS]"),
    ("\u65e5\u672c", "null", "null"),
    ("disconnected\x0a", "null", "null"),
    ("DISCONNECTED", "DISCONNECTED", "[DISCONNECTED]"),
    ("[PORTS, SELF_LOOPS]", "null", "[SELF_LOOPS, PORTS]"),
    ("[]", "null", "[]"),
    ("[ ]", "null", "[]"),
    ("PORTS,,COMPOUND", "null", "[PORTS, COMPOUND]"),
    ("[PORTS, nope]", "null", "null"),
    ("PORTS  compound", "null", "null"),
    ("PORTS  COMPOUND", "null", "[PORTS, COMPOUND]"),
    ("[ports,\x09clusters]\x0d\x0a", "null", "null"),
    ("[PORTS,\x09CLUSTERS]\x0d\x0a", "null", "[PORTS, CLUSTERS]"),
    ("[,]", "null", "[]"),
    ("[PORTS] [EDGE_LABELS]", "null", "[EDGE_LABELS, PORTS]"),
    ("2,3", "null", "[MULTI_EDGES, EDGE_LABELS]"),
    ("[2, x]", "null", "null"),
    ("[\u00e9]", "null", "null"),
    ("[\x01]", "null", "[]"),
    ("[PORTS;COMPOUND]", "null", "null"),
    ("PORTS\x0bCOMPOUND", "null", "[PORTS, COMPOUND]"),
    ("PORTS\u00a0COMPOUND", "null", "null"),
    ("[PORTS,\x01,COMPOUND]", "null", "[PORTS, COMPOUND]")]
  for (s, one, set) in cases do
    Tests.checkEq s!"ofJavaString? {repr s}"
      ((Elk.ElkEnum.ofJavaString? s : Option Elk.Graph.GraphFeature).map Elk.ElkEnum.javaName |>.getD "null") one
    Tests.checkEq s!"EnumSet.parse? {repr s}"
      ((Elk.Graph.EnumSet.parse? s : Option (Elk.EnumSet Elk.Graph.GraphFeature)).map (·.toJavaString) |>.getD "null") set
  -- ELK 0.12.1 (#1202): missing space fixed in GraphFeature.COMPOUND description
  Tests.checkEq "GraphFeature.compound description (#1202)"
    Elk.Graph.GraphFeature.compound.description
    "Edges that connect nodes from different hierarchy levels and are incident to compound nodes."

def suites : Array Tests.Suite := #[elkGraphUtilTests, graphIdentifierGeneratorTests, enumJavaStringTests]

end Tests.Graph
