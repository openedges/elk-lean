import Elk.Alg.Common.Spore.DepthFirstCompaction
import Elk.Alg.Spore.SporePhases
/-!
# `org.eclipse.elk.alg.spore.p3execution.ShrinkTreeCompactionPhase`

Port of `p3execution/shrink_tree_compaction_phase.rs` (elk-rs) and `ShrinkTreeCompactionPhase.java`:
the execution phase of the compaction. Compacts the spanning tree depth first with
`DepthFirstCompaction` (`Graph.orthogonalCompaction` restricts the translations to the axes).
The SVG debug output is not ported (TODO(debug)).

Without a tree: the processing order phase ran (`ShrinkTree` runs every phase, in order, for more
than one vertex), so the tree's root vertex was unknown (`MinSTPhase.convertTree`, only reachable
from `MaxSTPhase`, whose root is a copy of the vertex, not found when a coordinate is NaN). Java then
has a `Tree` with a `null` node, and `DepthFirstCompaction.compact` throws a `NullPointerException`
reading `root.node.rect` (its `debugOut` runs also without debug output).
-/
namespace Elk.Alg.Spore.P3Execution

open Elk.Core.Alg Elk.Core.Util Elk.Alg.Common.Spore Elk.Alg.Spore.Graph

namespace ShrinkTreeCompactionPhase

/-- `process(graph, progressMonitor)`: the shrink tree compaction phase. -/
def process (_graph : Unit) (monitor : ProgressMonitor) : SporeM Unit := do
  let _ ← monitor.begin "Shrinking tree compaction" 1.0
  let rootUnknown ← modifyGet fun g =>
    match g.tree with
    | none => (true, g)
    | some tree =>
      (false, { g with tree := some (DepthFirstCompaction.compactWithoutDebug tree g.orthogonalCompaction) })
  if rootUnknown then
    throw (IO.userError ("java.lang.NullPointerException: Cannot read field \"rect\" because " ++
      "\"org.eclipse.elk.alg.common.spore.DepthFirstCompaction.root.node\" is null"))
  monitor.done

/-- The `ShrinkTreeCompactionPhase` phase (no intermediate processors). -/
def phase : SporePhase :=
  { name := "ShrinkTreeCompactionPhase", process := process,
    getLayoutProcessorConfiguration := fun _ => noProcessors }

end ShrinkTreeCompactionPhase

end Elk.Alg.Spore.P3Execution
