import Elk.Core.Alg
import Elk.Core.LayoutProvider
import Elk.Core.Options
import Elk.Alg.TopdownPacking.GridElkNode
import Elk.Alg.TopdownPacking.INodeArranger
import Elk.Alg.TopdownPacking.NodeArrangementStrategy
import Elk.Alg.TopdownPacking.WhitespaceEliminationStrategy
import Elk.Alg.TopdownPacking.TopdownPackingPhases
import Elk.Alg.TopdownPacking.LeftRightTopDownNodePlacer
import Elk.Alg.TopdownPacking.BottomRowEqualWhitespaceEliminator
import Elk.Alg.TopdownPacking.Options.TopdownpackingOptions
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.topdownpacking.TopdownpackingLayoutProvider`

Port of `topdownpacking_layout_provider.rs` (elk-rs; Java `TopdownpackingLayoutProvider`):
assembles the two phases chosen by `NODE_ARRANGEMENT_STRATEGY` / `WHITESPACE_ELIMINATION_STRATEGY`
with an `AlgorithmAssembler` and runs them, and predicts the graph size for top-down layout
(`ITopdownLayoutProvider.getPredictedGraphSize`, registered with the provider like Java).

The strategy factories of Rust (`NodeArrangementStrategy::create_phase` / `create_arranger`,
`WhitespaceEliminationStrategy::create_phase`) are defined here (`phaseFactory`, `createArranger`)
to keep the enumerations free of dependencies on the phase implementations.
-/

namespace Elk.Alg.TopdownPacking

open Elk.Graph Elk.Core Elk.Core.Alg Elk.Core.Math Elk.Core.Util
open Elk.Alg.TopdownPacking.Options

/-- `ILayoutPhase<TopdownPackingPhases, GridElkNode>`. -/
abbrev TopdownPackingPhase := LayoutPhase GridM TopdownPackingPhases GridElkNode TopdownPackingProcessors
/-- `ILayoutPhaseFactory<TopdownPackingPhases, GridElkNode>`. -/
abbrev TopdownPackingPhaseFactory :=
  LayoutPhaseFactory GridM TopdownPackingPhases GridElkNode TopdownPackingProcessors

namespace NodeArrangementStrategy

/-- `NodeArrangementStrategy::create_arranger()`. -/
def createArranger : NodeArrangementStrategy → INodeArranger
  | .leftRightTopDownNodePlacer => LeftRightTopDownNodePlacer.arranger

/-- `NodeArrangementStrategy` as `ILayoutPhaseFactory` (`create_phase`). -/
def phaseFactory (s : NodeArrangementStrategy) : TopdownPackingPhaseFactory :=
  LayoutPhaseFactory.ofEnum "NodeArrangementStrategy" s
    (match s with | .leftRightTopDownNodePlacer => pure LeftRightTopDownNodePlacer.phase)

end NodeArrangementStrategy

namespace WhitespaceEliminationStrategy

/-- `WhitespaceEliminationStrategy` as `ILayoutPhaseFactory` (`create_phase`). -/
def phaseFactory (s : WhitespaceEliminationStrategy) : TopdownPackingPhaseFactory :=
  LayoutPhaseFactory.ofEnum "WhitespaceEliminationStrategy" s
    (match s with
      | .bottomRowEqualWhitespaceEliminator => pure BottomRowEqualWhitespaceEliminator.phase)

end WhitespaceEliminationStrategy

namespace TopdownpackingLayoutProvider

/-- `assemble_algorithm(graph)`: the processor list for the strategies set on the graph's node. -/
def assembleAlgorithm (graph : GridElkNode) : GridM (Array (LayoutProcessor GridM GridElkNode)) := do
  let assembler : AlgorithmAssembler GridM TopdownPackingPhases GridElkNode TopdownPackingProcessors ←
    AlgorithmAssembler.create (fun _ =>
      throw (IO.userError "java.lang.UnsupportedOperationException: topdown packing has no intermediate processors"))
  let props := (← ElkM.getNode graph.node).props
  let nodeArrangement := props.getD TopdownpackingOptions.NODE_ARRANGEMENT_STRATEGY default
  let whitespaceElimination := props.getD TopdownpackingOptions.WHITESPACE_ELIMINATION_STRATEGY default
  assembler.setPhase .p1NodeArrangement nodeArrangement.phaseFactory
  assembler.setPhase .p2WhitespaceElimination whitespaceElimination.phaseFactory
  assembler.build graph

/-- `layout(layout_graph, progress_monitor)`. -/
def layout (layoutGraph : NodeId) (monitor : ProgressMonitor) : ElkM Unit := do
  let wrapped := GridElkNode.new layoutGraph
  let run : GridM Unit := do
    let algorithm ← assembleAlgorithm wrapped
    let _ ← monitor.begin "Topdown Packing" algorithm.size.toFloat
    for processor in algorithm do
      let sub ← monitor.subTask fl1p0
      processor.process wrapped sub
    monitor.done
  StateRefT'.run' run wrapped

/-- `get_predicted_graph_size(graph)` (`ITopdownLayoutProvider`). -/
def predictedGraphSize (graph : NodeId) : ElkM KVector := do
  let strategy := (← ElkM.getNode graph).props.getD TopdownpackingOptions.NODE_ARRANGEMENT_STRATEGY default
  strategy.createArranger.getPredictedSize graph

/-- The registered `org.eclipse.elk.topdownpacking` layout provider. Java's
`TopdownpackingLayoutProvider` implements `ITopdownLayoutProvider`, so the top-down layout of
`RecursiveGraphLayoutEngine.layoutRecursively` sizes a child with children that this algorithm lays
out with `getPredictedGraphSize` (`predictedGraphSize`), and throws
`UnsupportedConfigurationException` when that child is a `HIERARCHICAL_NODE`
(`RecursiveGraphLayoutEngine.applyTopdownLayout`). It is the only `ITopdownLayoutProvider` of ELK
0.12.2. (elk-rs does not expose the interface through `AbstractLayoutProvider`, so it sizes such a
child from `TOPDOWN_HIERARCHICAL_NODE_WIDTH` / `_ASPECT_RATIO` instead.) -/
def provider : LayoutProvider :=
  { id := TopdownpackingOptions.ALGORITHM_ID
    layout := layout
    predictedGraphSize := some predictedGraphSize }

end TopdownpackingLayoutProvider

end Elk.Alg.TopdownPacking
