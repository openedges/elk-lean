import Std.Data.HashMap
import Elk.Graph
import Elk.Core.Alg
import Elk.Core.Options
import Elk.Core.Util.Java
import Elk.Core.Util.ProgressMonitor
import Elk.Alg.Radial.InternalProperties
import Elk.Alg.Radial.RadialLayoutPhases
import Elk.Alg.Radial.RadialUtil
import Elk.Alg.Radial.Options.AnnulusWedgeCriteria
import Elk.Alg.Radial.Options.RadialOptions
import Elk.Alg.Radial.Options.RadialTranslationStrategy
import Elk.Alg.Radial.Options.SortingStrategy
import Elk.Alg.Radial.P1Position.Wedge
import Elk.Alg.Radial.Sorting.IRadialSorter
import Elk.Alg.Radial.Sorting.PolarCoordinateSorter
import Elk.Alg.Radial.Intermediate.IntermediateProcessorStrategy
import Elk.Alg.Radial.Intermediate.Optimization
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.radial.p1position.EadesRadial`

Port of `eades_radial.rs` (elk-rs): phase 1 of the radial layout. Places the root in the middle
and the successors of every node on the next radius, in an annulus wedge proportional to the
number of leaves below them (algorithm of Peter Eades, "Drawing free trees", 1991).

Java semantics (agent OPT; elk-rs, which elk-lean followed before, differs in all three points):
* the wedge of a node is divided by the space the `WEDGE_CRITERIA` assigns to it
  (`AnnulusWedgeByNodeSpace` by default: the maximum of the node diagonal and the sum over its
  successors; `AnnulusWedgeByLeafs`: the number of leaves); elk-rs always uses the leaf count;
* `tau = 2 * Math.acos(currentRadius / currentRadius + radius)` keeps Java's operator precedence,
  `acos((currentRadius / currentRadius) + radius)`, which is `NaN` for a positive radius (and at the
  root), so the `tau` branch is taken only for radius 0 off the root; elk-rs computes
  `acos(currentRadius / (currentRadius + radius))`;
* with a sorter, every node calls `sorter.initialize(root)` and then `sorter.sort(successors)`
  (elk-rs: `sort_for_parent`).
The optimal rotation offset (`OPTIMIZATION_CRITERIA`) is searched over the 360 whole degrees with the
first strictly smaller evaluation winning. The wedge spaces depend only on the tree and the node
sizes, which this phase does not change, so they are computed once per node (`wedgeCache`; the same
sums in the same order as Java's recursion).

Cycles and depth (agent RAD): the first wedge space Java computes, `calculateWedgeSpace(root)` at
the start of `positionNodes(root)`, recurses over everything below the root without a visited set,
so a cycle reachable from the root ends the layout with `java.lang.StackOverflowError`; the walk
of the tree caches (`RadialUtil.getTreeCaches`) throws it at the same point. `positionNodes` keeps
an explicit stack of frames (`PlaceFrame`) in the order of the recursion, so deep trees do not use
the native stack.

This module also hosts the factories `AnnulusWedgeCriteria.create` and
`RadialTranslationStrategy.create` (the factory halves of the Rust option enums).
-/

namespace Elk.Alg.Radial.P1Position

open Elk.Graph Elk.Core.Alg Elk.Core.Util Elk.Alg.Radial.Options Elk.Alg.Radial.Sorting
open Elk.Alg.Radial.P1Position.Wedge Elk.Alg.Radial.Intermediate Elk.Alg.Radial.Intermediate.Optimization

/-- `CIRCLE_DEGREES`. -/
def CIRCLE_DEGREES : Nat := 360
/-- `DEGREE_TO_RAD`. -/
def DEGREE_TO_RAD : Float := Float.pi / 180.0

/-- `AnnulusWedgeCriteria::create()`. -/
def createAnnulusWedgeCriteria : AnnulusWedgeCriteria → IAnnulusWedgeCriteria
  | .leafNumber => AnnulusWedgeByLeafs.criteria
  | .nodeSize => AnnulusWedgeByNodeSpace.criteria

/-- `RadialTranslationStrategy::create()`: `none` has no evaluation. -/
def createEvaluation : RadialTranslationStrategy → Option IEvaluation
  | .none => Option.none
  | .edgeLength => some EdgeLengthOptimization.evaluation
  | .edgeLengthByPosition => some EdgeLengthPositionOptimization.evaluation
  | .crossingMinimizationByPosition => some CrossingMinimizationPosition.evaluation

namespace EadesRadial

/-- `IAnnulusWedgeCriteria.calculateWedgeSpace` of every node of `caches` (the tree below the
root). `AnnulusWedgeByLeafs` is the leaf count; `AnnulusWedgeByNodeSpace` is the maximum of
`sqrt(height * height + width * width)` and the sum of the successors' values left to right, which
the post-order computes after the values of all successors (the same sums in the same order as
Java's recursion). -/
def wedgeSpaces (g : ElkGraph) (criteria : AnnulusWedgeCriteria) (caches : RadialUtil.TreeCaches) :
    Std.HashMap NodeId Float :=
  match criteria with
  | .leafNumber => caches.leaves
  | .nodeSize => Wedge.AnnulusWedgeByNodeSpace.wedgeSpacesPure g caches

/-- A frame of `positionNodes`: the (sorted) successors of a placed node, the next one, the start
`alpha` of its wedge, the wedge share `s` of a unit of wedge space and the radius of the
successors. -/
private structure PlaceFrame where
  successors : Array NodeId
  next : Nat := 0
  alpha : Float
  s : Float
  childRadius : Float
  deriving Inhabited

/-- The first part of `positionNodes(node, currentRadius, minAlpha, maxAlpha, optimalOffset)`:
places `node` on the circle of `currentRadius` at the middle of its wedge `[minAlpha, maxAlpha]`
(rotated by `optimalOffset`), computes the wedge share of its successors and sorts them (with
`sorter.initialize(root)` before, as Java). -/
def placeNode (node root : NodeId) (radius : Float) (sorter : Option IRadialSorter)
    (successorCache : Std.HashMap NodeId (Array NodeId)) (wedgeCache : Std.HashMap NodeId Float)
    (currentRadius minAlpha maxAlpha optimalOffset : Float) : RadialM PlaceFrame := do
  let alphaPoint := (minAlpha + maxAlpha) / fl2p0 + optimalOffset
  let xPos := currentRadius * javaCos alphaPoint
  let yPos := currentRadius * javaSin alphaPoint
  RadialUtil.centerNodesOnRadi node xPos yPos
  let numberOfLeafs := (wedgeCache.get? node).getD fl1p0
  -- Java `2 * Math.acos(currentRadius / currentRadius + radius)` (operator precedence kept)
  let tau := fl2p0 * javaAcos (currentRadius / currentRadius + radius)
  let (s, alpha) :=
    if tau < maxAlpha - minAlpha then (tau / numberOfLeafs, (minAlpha + maxAlpha - tau) / fl2p0)
    else ((maxAlpha - minAlpha) / numberOfLeafs, minAlpha)
  let mut successors ← match successorCache.get? node with
    | some cached => pure cached
    | none => RadialUtil.getSuccessors node
  if let some sorter := sorter then
    sorter.init root
    successors ← sorter.sort successors
  return { successors, alpha, s, childRadius := currentRadius + radius }

/-- `positionNodes(root, 0, 0, 2 * PI, optimalOffset)`: places the root and, depth first, every
node below it in the order of Java's recursion (each child with its whole subtree before the next
child; a node of a DAG is placed again each time it is reached). An explicit stack of frames
(`PlaceFrame`) instead of the recursion; the tree caches have no cycle. -/
def positionNodes (root : NodeId) (radius : Float) (sorter : Option IRadialSorter)
    (successorCache : Std.HashMap NodeId (Array NodeId)) (wedgeCache : Std.HashMap NodeId Float)
    (optimalOffset : Float) : RadialM Unit := do
  let first ← placeNode root root radius sorter successorCache wedgeCache fl0p0 fl0p0
    (fl2p0 * Float.pi) optimalOffset
  let mut stack : Array PlaceFrame := #[first]
  while !stack.isEmpty do
    let top := stack.back!
    if h : top.next < top.successors.size then
      let child := top.successors[top.next]
      let numberOfChildLeafs := (wedgeCache.get? child).getD fl1p0
      let alpha := top.alpha
      -- Java adds `s * numberOfChildLeafs` after the recursive call; nothing below changes it
      stack := stack.set! (stack.size - 1)
        { top with next := top.next + 1, alpha := alpha + top.s * numberOfChildLeafs }
      let frame ← placeNode child root radius sorter successorCache wedgeCache top.childRadius alpha
        (alpha + top.s * numberOfChildLeafs) optimalOffset
      stack := stack.push frame
    else
      stack := stack.pop

/-- `translate(graph)`. -/
def translate (root : NodeId) (radius : Float) (sorter : Option IRadialSorter)
    (criteria : AnnulusWedgeCriteria) (optimizer : Option IEvaluation) : RadialM Unit := do
  -- the first `calculateWedgeSpace(root)` of Java walks the tree below the root; a cycle there is
  -- its `java.lang.StackOverflowError`
  let caches ← RadialUtil.getTreeCaches root
  let successorCache := caches.successors
  let wedgeCache ← ElkM.withGraph fun g => wedgeSpaces g criteria caches
  let mut optimalOffset := fl0p0
  let mut optimalValue := Float.maxValue
  if let some optimizer := optimizer then
    for i in [0:CIRCLE_DEGREES] do
      let offset := i.toFloat * DEGREE_TO_RAD
      positionNodes root radius sorter successorCache wedgeCache offset
      let translatedValue ← optimizer.evaluate root
      if translatedValue < optimalValue then
        optimalOffset := offset
        optimalValue := translatedValue
  positionNodes root radius sorter successorCache wedgeCache optimalOffset

/-- `process(graph, progress_monitor)`. -/
def process (graph : NodeId) (monitor : ProgressMonitor) : RadialM Unit := do
  let _ ← monitor.begin "Eades radial" 1.0
  if ← monitor.isLoggingEnabled then monitor.logGraph "After"
  let some root ← RadialUtil.rootFromGraph graph | return
  let props := (← ElkM.getNode graph).props
  let radius := (props.get RadialOptions.RADIUS).getD 0.0
  let sorter ← (props.getD RadialOptions.SORTER SortingStrategy.none).create
  let criteria := props.getD RadialOptions.WEDGE_CRITERIA AnnulusWedgeCriteria.nodeSize
  let optimizer := createEvaluation (props.getD RadialOptions.OPTIMIZATION_CRITERIA RadialTranslationStrategy.none)
  translate root radius sorter criteria optimizer
  if ← monitor.isLoggingEnabled then monitor.logGraph "After"
  monitor.done

/-- The phase (`ILayoutPhase`) with no processor configuration. -/
def phase : LayoutPhase RadialM RadialLayoutPhases NodeId IntermediateProcessorStrategy :=
  { name := "EadesRadial"
    process := process
    getLayoutProcessorConfiguration := fun _ => pure none }

end EadesRadial

end Elk.Alg.Radial.P1Position
