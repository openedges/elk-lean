import Elk.Core.Util.Java
import Elk.Alg.MrTree.Graph.TArena
/-!
# `org.eclipse.elk.alg.mrtree.intermediate.GraphBoundsProcessor`

Port of `intermediate/graph_bounds_processor.rs` (elk-rs): stores the bounding box of the node boxes
(`position` .. `position + size`) of the graph as `GRAPH_XMIN`, `GRAPH_YMIN`, `GRAPH_XMAX`,
`GRAPH_YMAX`. Like Java (`DoubleStream.min()`/`max()` = `reduce(Math::min)`/`reduce(Math::max)`,
then `getAsDouble()`), each bound folds `Math.min`/`Math.max` from the first node's value (a NaN
coordinate propagates), and a graph without nodes throws `NoSuchElementException`.
-/
namespace Elk.Alg.MrTree.Intermediate

open Elk.Core.Util Elk.Alg.MrTree.Graph

namespace GraphBoundsProcessor

/-- `GraphBoundsProcessor::process`. -/
def process (graph : TGraphId) (monitor : ProgressMonitor) : MrTreeM Unit := do
  discard <| monitor.begin "Process graph bounds" 1.0
  let nodes := (← MrTreeM.getGraph graph).nodes
  let some first := nodes[0]?
    | throw (IO.userError "java.util.NoSuchElementException: No value present")
  let n0 ← MrTreeM.getNode first
  let mut xmin := n0.position.x
  let mut ymin := n0.position.y
  let mut xmax := n0.position.x + n0.size.x
  let mut ymax := n0.position.y + n0.size.y
  for i in [1:nodes.size] do
    let n ← MrTreeM.getNode nodes[i]!
    xmin := javaMin xmin n.position.x
    ymin := javaMin ymin n.position.y
    xmax := javaMax xmax (n.position.x + n.size.x)
    ymax := javaMax ymax (n.position.y + n.size.y)
  MrTreeM.modifyGraph graph fun g =>
    { g with internal.graphXmin := xmin, internal.graphYmin := ymin,
             internal.graphXmax := xmax, internal.graphYmax := ymax }
  monitor.done

/-- The `GraphBoundsProcessor` (`IntermediateProcessorStrategy.GRAPH_BOUNDS_PROC`). -/
def processor : TreeProcessor := { name := "GraphBoundsProcessor", process }

end GraphBoundsProcessor

end Elk.Alg.MrTree.Intermediate
