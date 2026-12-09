import Elk.Alg.Common.Compaction.OneD.ScanlineConstraintCalculator
import Elk.Core.Util.Sort
/-!
# `org.eclipse.elk.alg.layered.compaction.oned.algs.ScanlineConstraintCalculator`

The layered copy of the scanline constraint calculation, used by the connected components
compaction (`OneDimensionalComponentsCompaction`). elk-rs has a single calculator for both copies
(ported as `org.eclipse.elk.alg.common.compaction.oned.ScanlineConstraintCalculator`, the default
of `OneDimensionalCompactor`); this module follows the Java class:

* the events are sorted by Java's `constraintsScanlineComparator`: `Double.compare` of the y
  coordinate, on equal y high ends before low ends. A zero-height hitbox is therefore deleted
  before it is inserted and stays active for the rest of the sweep (elk-rs inserts and deletes it
  together); the constraints it collects can form cycles, whose groups `LongestPathCompaction`
  never places (`NaN` coordinates in the end, eclipse-elk/elk#1249);
* the active intervals form a `TreeSet` keyed by the x centre: an interval whose centre equals an
  active one's is not inserted (this copy ignores the `false` of `TreeSet.add`, the common one
  throws "Invalid hitboxes"), and `lower`/`higher`/`remove` work by key, also for a node that is
  not in the set.

`sweep(n -> true, n -> 0.0)` enlarges no hitbox (the spacing is `0`). The handler runs as the pure
kernel `ScanlineConstraintCalculator.JavaKernel.run` of `alg.common` with
`rejectDuplicates := false`.
-/
namespace Elk.Alg.Layered.Compaction.OneD.Algs

open Elk.Core.Util Elk.Alg.Common.Compaction.OneD CompactM

namespace ScanlineConstraintCalculator

open Elk.Alg.Common.Compaction.OneD.ScanlineConstraintCalculator in
/-- `calculateConstraints(compactor)` (`sweep(n -> true, n -> 0.0)`): assigns `CNode.id := index`
and adds the constraints that the scanline over the low and high ends of all hitboxes finds. -/
def calculateConstraints : CompactM Unit := do
  let allNodes ← cNodeIds
  for h : i in [0:allNodes.size] do
    modifyCNode allNodes[i] fun c => { c with id := i }
  if allNodes.isEmpty then return
  let (ys, _) := eventKeys (← get).cGraph allNodes
  let events := stableSort (eventCodes allNodes.size) (javaKeyCmp ys)
  let r := (fun (g : CGraph) =>
      let (center, group) := Kernel.nodeData g allNodes
      JavaKernel.run false events center group 0 #[] (Array.replicate allNodes.size 0) #[] #[]) (← get).cGraph
  if !r.pushFrom.isEmpty then
    modify fun st => { st with cGraph := Kernel.applyPushes st.cGraph allNodes r }

end ScanlineConstraintCalculator

/-- `new ScanlineConstraintCalculator()` of `org.eclipse.elk.alg.layered.compaction.oned.algs`. -/
def ScanlineConstraintCalculator : ConstraintCalculationAlgorithm :=
  ⟨ScanlineConstraintCalculator.calculateConstraints⟩

end Elk.Alg.Layered.Compaction.OneD.Algs
