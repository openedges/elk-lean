import Elk.Graph
import Elk.Core.Options
import Elk.Core.Util.Java
import Elk.Core.Util.Sort
import Elk.Core.Util.JavaSort
import Elk.Alg.Radial.RadialUtil
import Elk.Alg.Radial.Options.SortingStrategy
import Elk.Alg.Radial.Sorting.IRadialSorter
import Elk.Alg.Radial.Sorting.IDSorter
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.radial.sorting.PolarCoordinateSorter`

Port of Java `PolarCoordinateSorter` (elk-rs `polar_coordinate_sorter.rs`): sorts the nodes of one
radius by their polar angle.

* `sortWithOffset` is `list.sort(RadialUtil.createPolarComparator(offset, 0))`: the angle of the
  `POSITION` *property* of every node (an unset one is Java's `NullPointerException`), compared
  with `DoubleMath.fuzzyCompare` (`epsilon = 1e-10`) by Java's `TimSort` (`javaSortByIO`);
* `initialize` (Java `initialize(root)`; also called by `sort` on the first use, on the tree root of
  its first node) creates a fresh `IDSorter`, sorts the successors of the root with the offset 0 and
  assigns increasing `ORDER_ID`s to the tree (`setIDForNodes`), the successors of every node sorted
  with the offset that the angle of the node's centre selects; `sort` then orders by `ORDER_ID` with
  the `IDSorter`.

`sortForParent` exists only in elk-rs (Java's `IRadialSorter` has `initialize` and `sort`); it sorts
the successors of a parent directly and does not touch the `ORDER_ID`s. Nothing calls it: Java's
`EadesRadial` calls `sorter.initialize(root)` and `sorter.sort(successors)`, and so does the port.

The state of the sorter (Java `idSorter != null`) is an `IO.Ref Bool`.

`initialize` and `sort` walk the tree like Java's recursions (`setIDForNodes` over the successors,
`RadialUtil.findRootOfNode` over the tree parents) with explicit stacks; a cycle that Java's
recursion would follow forever is its `java.lang.StackOverflowError` (agent RAD).

This module also hosts `SortingStrategy.create`, the factory half of the Rust
`sorting_strategy.rs`.
-/

namespace Elk.Alg.Radial.Sorting

open Elk.Graph Elk.Core.Options Elk.Core.Util Elk.Alg.Radial.Options

namespace PolarCoordinateSorter

/-- `DEGREE_45`. -/
def DEGREE_45 : Float := 0.25 * Float.pi
/-- `DEGREE_90`. -/
def DEGREE_90 : Float := 0.5 * Float.pi
/-- `DEGREE_135`. -/
def DEGREE_135 : Float := 0.75 * Float.pi
/-- `DEGREE_225`. -/
def DEGREE_225 : Float := 1.25 * Float.pi
/-- `DEGREE_270`. -/
def DEGREE_270 : Float := 1.5 * Float.pi
/-- `DEGREE_315`. -/
def DEGREE_315 : Float := 1.75 * Float.pi

/-- The polar angle of a `POSITION` shifted by `offset` (`RadialUtil.createPolarComparator`). -/
private def positionArc (position : Elk.Core.Math.KVector) (offset : Float) : Float :=
  let arc := javaAtan2 position.y position.x
  let arc := if arc < fl0p0 then arc + RadialUtil.TWO_PI else arc
  let arc := arc + offset
  if arc > RadialUtil.TWO_PI then arc - RadialUtil.TWO_PI else arc

/-- `nodes.sort(RadialUtil.createPolarComparator(offset, 0))`: Java's `List.sort` (`TimSort`,
`javaSortByIO`) with the comparator that reads the `POSITION` property of `node1`, then of `node2`;
an unset position is Java's `NullPointerException` at the first comparison that meets it
(`Cannot read field "x" because "position1" is null`, resp. `"position2"`). Lists with fewer than
two nodes are not compared. (elk-rs uses `(0, 0)` for an unset position.) -/
def sortWithOffset (nodes : Array NodeId) (offset : Float) : ElkM (Array NodeId) := do
  if nodes.size < 2 then return nodes
  let g ← get
  javaSortByIO nodes fun a b => do
    let some p1 := (g.node a).props.get CoreOptions.POSITION
      | throw (IO.userError "java.lang.NullPointerException: Cannot read field \"x\" because \"position1\" is null")
    let some p2 := (g.node b).props.get CoreOptions.POSITION
      | throw (IO.userError "java.lang.NullPointerException: Cannot read field \"x\" because \"position2\" is null")
    return RadialUtil.fuzzyCompare (positionArc p1 offset) (positionArc p2 offset) RadialUtil.EPSILON

/-- `node_arc(node)`: the polar angle of the node center (`0 .. 2 PI`). -/
def nodeArc (node : NodeId) : ElkM Float := do
  let n ← ElkM.getNode node
  let arc := javaAtan2 (n.y + n.height / 2.0) (n.x + n.width / 2.0)
  return if arc < 0.0 then arc + RadialUtil.TWO_PI else arc

/-- A call of Java's `setIDForNodes(nodes, idOffset)`: its nodes, the node being numbered, the
next id (`id`) and `nextLayerId`. -/
private structure IdFrame where
  nodes : Array NodeId
  next : Nat := 0
  id : Int
  nextLayerId : Int := 0
  deriving Inhabited

/-- The successors of `node` sorted by the polar angle with the offset that the angle of `node`
selects (`setIDForNodes`). -/
private def sortedSuccessors (node : NodeId) : ElkM (Array NodeId) := do
  let nodeSuccessors ← RadialUtil.getSuccessors node
  let arc ← nodeArc node
  if arc < DEGREE_45 || arc > DEGREE_315 then sortWithOffset nodeSuccessors Float.pi
  else if arc <= DEGREE_315 && arc > DEGREE_225 then sortWithOffset nodeSuccessors DEGREE_270
  else if arc <= DEGREE_225 && arc > DEGREE_135 then sortWithOffset nodeSuccessors fl0p0
  else if arc <= DEGREE_135 then sortWithOffset nodeSuccessors DEGREE_90
  else pure nodeSuccessors

/-- `setIDForNodes(nodes, idOffset)`: assigns `ORDER_ID`s to `nodes` and, recursively, to their
sorted successors (`nextLayerId = setIDForNodes(nodeSuccessors, nextLayerId)`); returns the next
free id. An explicit stack of calls (`IdFrame`) in the order of Java's recursion. A node that is
being numbered further up (a cycle below it) makes Java's recursion repeat itself until the stack
overflows: `java.lang.StackOverflowError`. -/
def setIdForNodes (nodes : Array NodeId) (idOffset : Int) : ElkM Int := do
  let mut stack : Array IdFrame := #[{ nodes, id := idOffset }]
  -- the node being numbered by every frame below the top
  let mut onPath : Std.HashSet NodeId := {}
  let mut result := idOffset
  while !stack.isEmpty do
    let top := stack.back!
    if h : top.next < top.nodes.size then
      let node := top.nodes[top.next]
      if onPath.contains node then RadialUtil.throwStackOverflow
      ElkM.setNodeProp node RadialOptions.ORDER_ID top.id
      let nodeSuccessors ← sortedSuccessors node
      stack := stack.set! (stack.size - 1) { top with id := top.id + 1 }
      onPath := onPath.insert node
      stack := stack.push { nodes := nodeSuccessors, id := top.nextLayerId }
    else
      stack := stack.pop
      result := top.id
      if !stack.isEmpty then
        let parent := stack.back!
        onPath := onPath.erase parent.nodes[parent.next]!
        stack := stack.set! (stack.size - 1)
          { parent with next := parent.next + 1, nextLayerId := top.id }
  return result

/-- `initialize(root)`: marks the sorter initialised and assigns the `ORDER_ID`s of the tree. -/
def initializeSorter (initialized : IO.Ref Bool) (root : NodeId) : ElkM Unit := do
  initialized.set true
  let successors ← RadialUtil.getSuccessors root
  let sorted ← sortWithOffset successors 0.0
  let _ ← setIdForNodes sorted 0

/-- `sort(nodes)`: initialises from the tree root of the first node on first use, then sorts by
`ORDER_ID`. -/
def sort (initialized : IO.Ref Bool) (nodes : Array NodeId) : ElkM (Array NodeId) := do
  if nodes.isEmpty then return nodes
  if !(← initialized.get) then
    let root ← RadialUtil.findRootOfNode nodes[0]!
    initializeSorter initialized root
  IDSorter.sort nodes

/-- elk-rs `sort_for_parent(nodes, parent, root, is_root_level)` (no Java counterpart, no caller):
sorts the successors of `parent` directly with the offset derived from the location of `parent`. -/
def sortForParent (nodes : Array NodeId) (parent : NodeId) (isRootLevel : Bool) :
    ElkM (Array NodeId) := do
  if nodes.isEmpty then return nodes
  let offset ← if isRootLevel then pure 0.0 else do
    let arc ← nodeArc parent
    pure (if !(DEGREE_45 <= arc && arc <= DEGREE_315) then Float.pi
      else if arc > DEGREE_225 then DEGREE_270
      else if arc > DEGREE_135 then 0.0
      else DEGREE_90)
  sortWithOffset nodes offset

/-- `PolarCoordinateSorter::default()`: a fresh, uninitialised sorter. -/
def create : IO IRadialSorter := do
  let initialized ← IO.mkRef false
  return {
    sort := fun nodes => sort initialized nodes
    init := fun root => initializeSorter initialized root
    sortForParent := fun nodes parent _ isRootLevel => sortForParent nodes parent isRootLevel }

end PolarCoordinateSorter

end Elk.Alg.Radial.Sorting

namespace Elk.Alg.Radial.Options.SortingStrategy

open Elk.Alg.Radial.Sorting

/-- `SortingStrategy::create()`: `none` has no sorter. -/
def create : SortingStrategy → IO (Option IRadialSorter)
  | .none => pure Option.none
  | .polarCoordinate => do return some (← PolarCoordinateSorter.create)
  | .id => pure (some IDSorter.sorter)

end Elk.Alg.Radial.Options.SortingStrategy
