import Tests.Framework
import Elk.Alg.Layered
/-!
# Tests for `org.eclipse.elk.alg.layered.InteractiveLayeredGraphVisitor`

Port of upstream `org.eclipse.elk.alg.layered.InteractiveLayeredGraphVisitorTest` (ELK 0.12.2,
including `#1221`), plus unit checks for `LayerConstraint` translation, `setInteractiveStrategies`,
non-layered algorithm skipping, `IN_LAYER_PRED_OF`, and `POSITION_CHOICE_CONSTRAINT`.
-/
namespace Tests.Layered.InteractiveVisitor

open Tests Elk Elk.Graph Elk.Core Elk.Core.Math Elk.Core.Options Elk.Core.Util
open Elk.Alg.Layered Elk.Alg.Layered.Options

private def directions : Array Direction := #[.right, .left, .down, .up]

/-- Builds `n0 -> n1, n0 -> n2, n1 -> n3, n2 -> n3, n3 -> n4, n3 -> n5` with `direction` and
`GENERATE_POSITION_AND_LAYER_IDS = true`. -/
private def buildGraph (direction : Direction) : ElkGraph × NodeId × Array NodeId := Id.run do
  let (g, parent) := ElkGraphUtil.createGraph
  let g := g.setNodeProp parent CoreOptions.ALGORITHM LayeredOptions.ALGORITHM_ID
  let g := g.setNodeProp parent CoreOptions.DIRECTION direction
  let g := g.setNodeProp parent LayeredOptions.GENERATE_POSITION_AND_LAYER_IDS true
  let mut g := g
  let mut nodes : Array NodeId := #[]
  for i in [0:6] do
    let (g', n) := g.createNode (some parent)
    g := g'.modifyNode n fun nd => { nd with identifier := some s!"n{i}", width := 30.0, height := 30.0 }
    nodes := nodes.push n
  let edges : Array (Nat × Nat) := #[(0, 1), (0, 2), (1, 3), (2, 3), (3, 4), (3, 5)]
  for (s, t) in edges do
    let (g', _) := ElkGraphUtil.createSimpleEdge g (.node nodes[s]!) (.node nodes[t]!)
    g := g'
  return (g, parent, nodes)

/-- Runs layout → `InteractiveLayeredGraphVisitor.visit` → layout on `parent`. -/
private def layoutVisitLayout (g : ElkGraph) (parent : NodeId) : IO ElkGraph := do
  let (_, g) ← ElkM.run (do
    RecursiveGraphLayoutEngine.layout parent ProgressMonitor.null
    InteractiveLayeredGraphVisitor.visitor.visit (.node parent)
    RecursiveGraphLayoutEngine.layout parent ProgressMonitor.null) g
  return g

private def isHorizontal : Direction → Bool
  | .right | .left => true
  | _ => false

/-- The coordinate along the layout direction, which tells the layers apart. -/
private def layerCoordinate (g : ElkGraph) (node : NodeId) (direction : Direction) : Float :=
  let nd := g.node node
  if isHorizontal direction then nd.x else nd.y

/-- The coordinate within a layer. -/
private def inLayerCoordinate (g : ElkGraph) (node : NodeId) (direction : Direction) : Float :=
  let nd := g.node node
  if isHorizontal direction then nd.y else nd.x

/-- Port of upstream `org.eclipse.elk.alg.layered.InteractiveLayeredGraphVisitorTest`. -/
def upstreamTests : Suite := suite "layered.InteractiveLayeredGraphVisitorTest" do
  -- testSuccessorConstraintToConnectedNodeIsIgnored (#1221)
  for direction in directions do
    let (g, parent, n) := buildGraph direction
    let g := g.setNodeProp n[3]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF "n4"
    let g ← layoutVisitLayout g parent
    check s!"testSuccessorConstraintToConnectedNodeIsIgnored ({direction})"
      (layerCoordinate g n[3]! direction != layerCoordinate g n[4]! direction)
  -- testPredecessorAndSuccessorConstraintsToConnectedNodesAreIgnored (#1221)
  for direction in directions do
    let (g, parent, n) := buildGraph direction
    let g := g.setNodeProp n[3]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF "n2"
    let g := g.setNodeProp n[3]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF "n4"
    let g ← layoutVisitLayout g parent
    check s!"testPredecessorAndSuccessorConstraintsToConnectedNodesAreIgnored n3 vs n2 ({direction})"
      (layerCoordinate g n[3]! direction != layerCoordinate g n[2]! direction)
    check s!"testPredecessorAndSuccessorConstraintsToConnectedNodesAreIgnored n3 vs n4 ({direction})"
      (layerCoordinate g n[3]! direction != layerCoordinate g n[4]! direction)
  -- testSuccessorConstraintInLayerIsKept
  for direction in directions do
    let (g, parent, n) := buildGraph direction
    let g := g.setNodeProp n[4]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_SUCC_OF "n5"
    let g ← layoutVisitLayout g parent
    check s!"testSuccessorConstraintInLayerIsKept ({direction})"
      (inLayerCoordinate g n[5]! direction < inLayerCoordinate g n[4]! direction)

/-- Additional unit tests for `InteractiveLayeredGraphVisitor`. -/
def visitorUnitTests : Suite := suite "layered.InteractiveLayeredGraphVisitor" do
  -- IN_LAYER_PRED_OF within a layer
  let (g, parent, n) := buildGraph .right
  let g := g.setNodeProp n[5]! LayeredOptions.CROSSING_MINIMIZATION_IN_LAYER_PRED_OF "n4"
  let g ← layoutVisitLayout g parent
  check "inLayerPredOf moves n5 before n4"
    (inLayerCoordinate g n[5]! .right < inLayerCoordinate g n[4]! .right)
  -- POSITION_CHOICE_CONSTRAINT = 0 moves n5 before n4
  let (g, parent, n) := buildGraph .right
  let g := g.setNodeProp n[5]! LayeredOptions.CROSSING_MINIMIZATION_POSITION_CHOICE_CONSTRAINT (0 : Int)
  let g ← layoutVisitLayout g parent
  check "positionChoiceConstraint 0 moves n5 before n4"
    (inLayerCoordinate g n[5]! .right < inLayerCoordinate g n[4]! .right)
  -- LayerConstraint FIRST / LAST translation and interactive strategies
  let (g, parent, n) := buildGraph .right
  let g := g.setNodeProp n[0]! LayeredOptions.LAYERING_LAYER_CONSTRAINT LayerConstraint.first
  let g := g.setNodeProp n[5]! LayeredOptions.LAYERING_LAYER_CONSTRAINT LayerConstraint.last
  let (_, g) ← ElkM.run (do
    RecursiveGraphLayoutEngine.layout parent ProgressMonitor.null
    InteractiveLayeredGraphVisitor.visitor.visit (.node parent)) g
  checkEq "FIRST translated to layerChoiceConstraint 0"
    ((g.node n[0]!).props.get LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT) (some (0 : Int))
  checkEq "FIRST layerConstraint reset to NONE"
    ((g.node n[0]!).props.get LayeredOptions.LAYERING_LAYER_CONSTRAINT) (some LayerConstraint.none)
  checkEq "LAST translated to LAST_LAYER_INDEX"
    ((g.node n[5]!).props.get LayeredOptions.LAYERING_LAYER_CHOICE_CONSTRAINT)
    (some InteractiveLayeredGraphVisitor.LAST_LAYER_INDEX)
  checkEq "LAST layerConstraint reset to NONE"
    ((g.node n[5]!).props.get LayeredOptions.LAYERING_LAYER_CONSTRAINT) (some LayerConstraint.none)
  let rp := (g.node parent).props
  checkEq "semiInteractive enabled" (rp.get LayeredOptions.CROSSING_MINIMIZATION_SEMI_INTERACTIVE) (some true)
  checkEq "layeringStrategy interactive" (rp.get LayeredOptions.LAYERING_STRATEGY) (some LayeringStrategy.interactive)
  checkEq "cycleBreakingStrategy interactive" (rp.get LayeredOptions.CYCLE_BREAKING_STRATEGY) (some CycleBreakingStrategy.interactive)
  checkEq "considerModelOrder disabled" (rp.get LayeredOptions.CONSIDER_MODEL_ORDER_STRATEGY) (some OrderingStrategy.none)
  checkEq "forceNodeModelOrder disabled" (rp.get LayeredOptions.CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER) (some false)
  checkEq "crossingMinimizationStrategy layerSweep"
    (rp.get LayeredOptions.CROSSING_MINIMIZATION_STRATEGY) (some CrossingMinimizationStrategy.layerSweep)
  -- Non-layered algorithm is skipped
  let (g2, root2) := ElkGraphUtil.createGraph
  let g2 := g2.setNodeProp root2 CoreOptions.ALGORITHM "org.eclipse.elk.box"
  let (g2, _) := g2.createNode (some root2)
  let (_, g2) ← ElkM.run (InteractiveLayeredGraphVisitor.visitor.visit (.node root2)) g2
  check "non-layered algorithm untouched"
    (!(g2.node root2).props.has LayeredOptions.CROSSING_MINIMIZATION_SEMI_INTERACTIVE)

def suites : Array Tests.Suite := #[upstreamTests, visitorUnitTests]

end Tests.Layered.InteractiveVisitor
