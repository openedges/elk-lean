import Elk.Alg.Layered.LayeredPhases
import Elk.Alg.Layered.Graph.Transform.LGraphAdapters
import Elk.Alg.Common.NodeSpacing.NodeDimensionCalculation
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.intermediate.InnermostNodeMarginCalculator`

Port of elk-rs `intermediate/innermost_node_margin_calculator.rs` (Java
`InnermostNodeMarginCalculator`): "Sets the node margins. Node margins are influenced by both port
positions and sizes and label positions and sizes. Furthermore, comment boxes that are put next to
regular nodes also contribute to the margins."

Slot: before phase 4. Precondition: the port positions and label positions are fixed
(`LabelAndNodeSizeProcessor`). The margins of all layer nodes are computed identically to
`NodeMarginCalculator.new.excludeEdgeHeadTailLabels.process` on
`LGraphAdapters.adapt(graph, false, false, |_| true)` (every layer node, node labels, ports and
port labels; edge head/tail labels are excluded and handled by `EndLabelPreprocessor`).

Arena fast path: `process` reads `LGraphArena` directly in a single `modify` pass with unboxed
bounding-box coordinates (zero `LGraphAdapters` closures, `IO.Ref`s, `NodeSnapshot` `HashSet`s or
intermediate `ElkRectangle` allocations). `processReference` keeps the generic adapter path as a
differential-test oracle.
-/
namespace Elk.Alg.Layered.Intermediate

open Elk.Graph Elk.Core Elk.Core.Alg Elk.Core.Math Elk.Core.Util Elk.Alg.Layered Elk.Alg.Layered.Graph LayeredM
open Elk.Alg.Layered.Graph.Transform Elk.Alg.Common.NodeSpacing

namespace InnermostNodeMarginCalculator

/-- Shared zero margin for layer nodes without labels or ports. -/
private def ZERO_MARGIN : ElkMargin := {}

/-- Whether the margin of `nd` is zero without computing it: no labels, no ports and a finite position
and size (a non-finite one gives Java's `Math.max(0, NaN)` = `NaN` margins). -/
@[inline] private def hasZeroMargin (nd : LNode) : Bool :=
  nd.labels.isEmpty && nd.ports.isEmpty && (nd.position.x + nd.position.y + nd.size.x + nd.size.y).isFinite

/-- Computes the margin of `node` directly from `a : LGraphArena` (exact equivalent of
`NodeMarginCalculator.new.excludeEdgeHeadTailLabels.processNodeWithSpacing` on `LGraphAdapters`):
unboxed scalar bounding-box union over node bounds, node labels, ports and port labels, with Java's
`Math.min`/`Math.max` (`ElkRectangle.union`, `Math.max(0, …)`): a `NaN` port position (a `FIXED_RATIO`
port of a node of size `0`) makes the margins `NaN` like in Java. -/
def marginOfNode (a : LGraphArena) (node : LNodeId) : ElkMargin := Id.run do
  let nd := a.node node
  if hasZeroMargin nd then return ZERO_MARGIN
  let nx := nd.position.x
  let ny := nd.position.y
  let nw := nd.size.x
  let nh := nd.size.y
  let mut bx := nx
  let mut by_ := ny
  let mut bw := nw
  let mut bh := nh
  for label in nd.labels do
    let lb := a.label label
    let ox := lb.position.x + nx
    let oy := lb.position.y + ny
    let ow := lb.size.x
    let oh := lb.size.y
    let x1 := javaMin bx ox
    let y1 := javaMin by_ oy
    let x2 := javaMax (bx + bw) (ox + ow)
    let y2 := javaMax (by_ + bh) (oy + oh)
    if x2 < x1 then bx := x2; bw := x1 - x2 else bx := x1; bw := x2 - x1
    if y2 < y1 then by_ := y2; bh := y1 - y2 else by_ := y1; bh := y2 - y1
  for port in nd.ports do
    let pt := a.port port
    let portX := pt.position.x + nx
    let portY := pt.position.y + ny
    let pw := pt.size.x
    let ph := pt.size.y
    let x1 := javaMin bx portX
    let y1 := javaMin by_ portY
    let x2 := javaMax (bx + bw) (portX + pw)
    let y2 := javaMax (by_ + bh) (portY + ph)
    if x2 < x1 then bx := x2; bw := x1 - x2 else bx := x1; bw := x2 - x1
    if y2 < y1 then by_ := y2; bh := y1 - y2 else by_ := y1; bh := y2 - y1
    for label in pt.labels do
      let lb := a.label label
      let ox := lb.position.x + portX
      let oy := lb.position.y + portY
      let ow := lb.size.x
      let oh := lb.size.y
      let x1 := javaMin bx ox
      let y1 := javaMin by_ oy
      let x2 := javaMax (bx + bw) (ox + ow)
      let y2 := javaMax (by_ + bh) (oy + oh)
      if x2 < x1 then bx := x2; bw := x1 - x2 else bx := x1; bw := x2 - x1
      if y2 < y1 then by_ := y2; bh := y1 - y2 else by_ := y1; bh := y2 - y1
  return {
    top := javaMax fl0p0 (ny - by_)
    bottom := javaMax fl0p0 (by_ + bh - (ny + nh))
    left := javaMax fl0p0 (nx - bx)
    right := javaMax fl0p0 (bx + bw - (nx + nw)) }

/-- Updates `nodes[idx].margin` in place (isolated from `LGraphArena` so `nodes` stays RC=1). -/
@[noinline] private def setNodeMarginAt (nodes : Array LNode) (idx : Nat) (m : ElkMargin) : Array LNode :=
  nodes.modifyIn idx fun nd => { nd with margin := m }

/-- Resets `a` before mutating `a.nodes` so `a.nodes` stays RC=1 (no array copy). -/
@[noinline] private def writeNodeMargin (a : LGraphArena) (n : LNodeId) (m : ElkMargin) : LGraphArena :=
  match a with
  | ⟨graphs, nodes, ports, edges, labels, layers, errorNode⟩ =>
    ⟨graphs, setNodeMarginAt nodes n.idx m, ports, edges, labels, layers, errorNode⟩

/-- Updates the margins of `nodes[i:]` in place on `a`. -/
private partial def processNodesLoop (nodes : Array LNodeId) (i : Nat) (a : LGraphArena) : LGraphArena :=
  if h : i < nodes.size then
    let n := nodes[i]
    let nd := a.node n
    if hasZeroMargin nd then
      let m0 := nd.margin
      if (m0.top.toBits ||| m0.bottom.toBits ||| m0.left.toBits ||| m0.right.toBits) == 0 then
        processNodesLoop nodes (i + 1) a
      else
        processNodesLoop nodes (i + 1) (writeNodeMargin a n ZERO_MARGIN)
    else
      let m := marginOfNode a n
      processNodesLoop nodes (i + 1) (writeNodeMargin a n m)
  else a

/-- Updates the margins of all nodes in `layers[i:]` in place on `a`. -/
private partial def processLayersLoop (layers : Array LayerId) (i : Nat) (a : LGraphArena) : LGraphArena :=
  if h : i < layers.size then
    let nodes := (a.layer layers[i]).nodes
    processLayersLoop layers (i + 1) (processNodesLoop nodes 0 a)
  else a

/-- Generic adapter reference implementation (kept for differential tests). -/
def processReference (graph : LGraphId) (monitor : ProgressMonitor) : LayeredM Unit := do
  let _ ← monitor.begin "Node margin calculation" 1.0
  let adapter ← LGraphAdapters.adapt graph false false fun _ => true
  (NodeDimensionCalculation.getNodeMarginCalculator adapter).excludeEdgeHeadTailLabels.process adapter graph
  monitor.done

/-- `process(layeredGraph, monitor)` (Rust `process`): direct `LGraphArena` calculation identical to
`NodeDimensionCalculation.getNodeMarginCalculator(adapter).excludeEdgeHeadTailLabels().process()`. -/
def process (graph : LGraphId) (monitor : ProgressMonitor) : LayeredM Unit := do
  let _ ← monitor.begin "Node margin calculation" 1.0
  modify fun a =>
    let layers := (a.graph graph).layers
    processLayersLoop layers 0 a
  monitor.done

/-- The `InnermostNodeMarginCalculator` processor. -/
def processor : LayeredProcessor := { name := "InnermostNodeMarginCalculator", process := process }

end InnermostNodeMarginCalculator

builtin_initialize registerInnermostNodeMarginCalculator : Unit ←
  IntermediateProcessorStrategy.register .innermostNodeMarginCalculator InnermostNodeMarginCalculator.processor

end Elk.Alg.Layered.Intermediate
