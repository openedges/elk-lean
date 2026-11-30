import Elk.Alg.Layered.Graph.LGraphUtil
import Elk.Core.Util.Java
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.intermediate.wrapping.GraphStats`

Port of the `GraphStats` struct of elk-rs `intermediate/single_edge_graph_wrapper.rs`. Java
computes the widths, heights and allowed cuts lazily; elk-rs (and this port) computes everything
eagerly in the constructor, before any processor modifies the graph, which yields the same values.
The Java `getApproximate*` methods were not ported by elk-rs and are omitted.

Option reads: the stored value, else the property default; `ASPECT_RATIO` falls back to Java's
`LayeredOptions.ASPECT_RATIO` default `1.6f` (`ASPECT_RATIO_DEFAULT`; elk-rs used `1.0`). The widths
and heights use Java's addition order and `Math.max` (agent COV).
-/

namespace Elk.Alg.Layered.Intermediate.Wrapping

open Elk.Graph Elk.Core Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Alg.Layered.Graph
  Elk.Alg.Layered.Options LayeredM

/-- `GraphStats`: statistics about a layered graph used by the cut index calculators. -/
structure GraphStats where
  /-- `dar`: the desired aspect ratio, adjusted to the layout direction. -/
  dar : Float
  /-- `longestPath`: the number of layers. -/
  longestPath : Nat
  /-- `getMaxWidth()`. -/
  maxWidth : Float
  /-- `getMaxHeight()`. -/
  maxHeight : Float
  /-- `getSumWidth()`. -/
  sumWidth : Float
  /-- `getWidths()`: per layer the widest node (plus margins and layer spacing). -/
  widths : Array Float
  /-- `getHeights()`: per layer the summed node heights (plus margins and in-layer spacing). -/
  heights : Array Float
  /-- `getCutsAllowed()`: whether a cut *before* layer `i` is allowed. -/
  cutsAllowed : Array Bool
  /-- Precomputed `isCutAllowedForMultiEdge(i)` for every layer index `i`. -/
  cutsAllowedForMultiEdge : Array Bool
  /-- Configured `WRAPPING_STRATEGY` of the graph (`isCutAllowedForWrapping`). -/
  wrappingStrategy : WrappingStrategy
  deriving Inhabited, Repr

namespace GraphStats

/-- `determineLayerWidth(layer)`: the maximum (`Math.max`) of `size.x + margin.right + margin.left +
spacing` (Java's addition order; elk-rs added `left` first) over the layer's nodes, `0` if empty. -/
def determineLayerWidth (layer : LayerId) (spacing : Float) : LayeredM Float := do
  let mut maxWidth : Float := 0.0
  for node in (← getLayer layer).nodes do
    let nd ← getNode node
    let nodeWidth := nd.size.x + nd.margin.right + nd.margin.left + spacing
    maxWidth := javaMax maxWidth nodeWidth
  return maxWidth

/-- `determineLayerHeight(layer)`: the sum of `size.y + margin.bottom + margin.top +
inLayerSpacing` over the layer's nodes, plus for every incoming edge from a `NORTH_SOUTH_PORT`
dummy the height (with margins) of that dummy's `ORIGIN` node. -/
def determineLayerHeight (layer : LayerId) (inLayerSpacing : Float) : LayeredM Float := do
  let mut layerHeight : Float := 0.0
  for node in (← getLayer layer).nodes do
    let incomingEdges ← withArena (·.nodeIncomingEdges node)
    let nd ← getNode node
    layerHeight := layerHeight + (nd.size.y + nd.margin.bottom + nd.margin.top + inLayerSpacing)
    for incomingEdge in incomingEdges do
      let some sourcePort := (← getEdge incomingEdge).source | continue
      let some sourceNode := (← getPort sourcePort).owner | continue
      let src ← getNode sourceNode
      if src.type != .northSouthPort then continue
      if let some (.lNode originNode) := src.internal.origin then
        let origin ← getNode originNode
        layerHeight := layerHeight + (origin.size.y + origin.margin.bottom + origin.margin.top)
  return layerHeight

/-- Pure arena check for `isLabelLayer(layer)`. -/
private def isLabelLayerPure (a : LGraphArena) (layer : LayerId) : Bool := Id.run do
  for node in (a.layer layer).nodes do
    if (a.node node).type == .label then return true
  return false

/-- `isLabelLayer(layer)`: whether `layer` contains any edge-label dummy (`NodeType.label`). -/
def isLabelLayer (layer : LayerId) : LayeredM Bool :=
  withArena (isLabelLayerPure · layer)

/-- Zero-allocation pure check of the single-edge incoming-pair condition for `layer`. -/
private def isCutAllowedEdgesPure (a : LGraphArena) (layer : LayerId) : Bool := Id.run do
  let mut targetNode : Option LNodeId := none
  let mut sourceNode : Option LNodeId := none
  for target in (a.layer layer).nodes do
    for port in (a.node target).ports do
      for edge in (a.port port).incomingEdges do
        match targetNode with
        | some existing => if existing != target then return false
        | none => targetNode := some target
        let some sp := (a.edge edge).source | continue
        let some source := (a.port sp).owner | continue
        match sourceNode with
        | some existing => if existing != source then return false
        | none => sourceNode := some source
  return true

/-- `isCutAllowed(layer, previousLayer)`: a cut before `layer` is forbidden when either `layer`
or `previousLayer` is a label dummy layer; otherwise it is allowed if all incoming edges of
`layer` connect the same pair of nodes. -/
def isCutAllowedLayer (layer : LayerId) (previousLayer : Option LayerId := none) : LayeredM Bool :=
  withArena fun a =>
    if isLabelLayerPure a layer then false
    else if previousLayer.any (isLabelLayerPure a) then false
    else isCutAllowedEdgesPure a layer

/-- Computes `(cutsAllowed, cutsAllowedForMultiEdge)` in a single pass over `layers`, reusing
precomputed `isLabelLayerPure` flags and avoiding per-node edge-array allocations. -/
private def initBothCutsAllowedPure (a : LGraphArena) (graph : LGraphId) (layers : Array LayerId) :
    Array Bool × Array Bool := Id.run do
  let n := layers.size
  let mut labelLayers : Array Bool := Array.mkEmpty n
  for layer in layers do
    labelLayers := labelLayers.push (isLabelLayerPure a layer)
  let mut cutsAllowed := Array.replicate n false
  let mut cutsAllowedForMultiEdge := Array.replicate n false
  for h : idx in [1:n] do
    let notAdjLabel := !labelLayers[idx - 1]! && !labelLayers[idx]!
    cutsAllowedForMultiEdge := cutsAllowedForMultiEdge.set! idx notAdjLabel
    cutsAllowed := cutsAllowed.set! idx (notAdjLabel && isCutAllowedEdgesPure a layers[idx])
  let gr := a.graph graph
  if gr.props.has LayeredOptions.WRAPPING_VALIDIFY_FORBIDDEN_INDICES then
    let forbidden := (gr.props.get LayeredOptions.WRAPPING_VALIDIFY_FORBIDDEN_INDICES).getD #[]
    for f in forbidden do
      if f > 0 && f < (n : Int) then
        let fi := f.toNat
        cutsAllowed := cutsAllowed.set! fi false
        cutsAllowedForMultiEdge := cutsAllowedForMultiEdge.set! fi false
  return (cutsAllowed, cutsAllowedForMultiEdge)

/-- `initCutAllowed()`: computes default `isCutAllowed(layers[i], layers[i - 1])` for `i ≥ 1`
(index 0 is always `false`) and then applies `WRAPPING_VALIDIFY_FORBIDDEN_INDICES` on top. -/
def initCutAllowed (graph : LGraphId) (layers : Array LayerId) : LayeredM (Array Bool) :=
  withArena fun a => (initBothCutsAllowedPure a graph layers).1

/-- Precomputes `isCutAllowedForMultiEdge(i)` for every layer `i`: `false` for `0`, otherwise
`false` when `i` is in `WRAPPING_VALIDIFY_FORBIDDEN_INDICES` or adjacent to a label dummy layer. -/
def initCutAllowedForMultiEdge (graph : LGraphId) (layers : Array LayerId) : LayeredM (Array Bool) :=
  withArena fun a => (initBothCutsAllowedPure a graph layers).2

/-- `GraphStats(graph)` (Rust `GraphStats::new`). -/
def new (graph : LGraphId) : LayeredM GraphStats := do
  let gr ← getGraph graph
  let direction := (gr.props.get LayeredOptions.DIRECTION).getD .undefined
  let aspectRatio := (gr.props.get LayeredOptions.ASPECT_RATIO).getD LayeredOptions.ASPECT_RATIO_DEFAULT
  let correction := (gr.props.get LayeredOptions.WRAPPING_CORRECTION_FACTOR).getD fl1p0
  let dar := match direction with
    | .left | .right | .undefined => aspectRatio * correction
    | _ => fl1p0 / (aspectRatio * correction)
  let spacing := (gr.props.get LayeredOptions.SPACING_NODE_NODE_BETWEEN_LAYERS).getD fl0p0
  let inLayerSpacing := (gr.props.get LayeredOptions.SPACING_NODE_NODE).getD fl0p0
  let wrappingStrategy := (gr.props.get LayeredOptions.WRAPPING_STRATEGY).getD .off
  let layers := gr.layers
  let mut widths : Array Float := #[]
  let mut heights : Array Float := #[]
  for layer in layers do
    widths := widths.push (← determineLayerWidth layer spacing)
    heights := heights.push (← determineLayerHeight layer inLayerSpacing)
  -- Java `stream().reduce(Math::max).get()` / `reduce((a, b) -> a + b).get()`: a left fold from the
  -- first layer (the processors return before for an empty layering)
  let maxWidth := if widths.isEmpty then fl0p0 else (widths.extract 1 widths.size).foldl javaMax widths[0]!
  let maxHeight := if heights.isEmpty then fl0p0 else (heights.extract 1 heights.size).foldl javaMax heights[0]!
  let sumWidth := if widths.isEmpty then fl0p0 else (widths.extract 1 widths.size).foldl (· + ·) widths[0]!
  let (cutsAllowed, cutsAllowedForMultiEdge) ← withArena (initBothCutsAllowedPure · graph layers)
  return { dar, longestPath := layers.size, maxWidth, maxHeight, sumWidth, widths, heights,
           cutsAllowed, cutsAllowedForMultiEdge, wrappingStrategy }

/-- `isCutAllowed(layerIndex)`: `false` outside the layer range (Rust `get(..)` → `false`). -/
def isCutAllowed (gs : GraphStats) (layerIndex : Int) : Bool :=
  if layerIndex < 0 then false else gs.cutsAllowed.getD layerIndex.toNat false

/-- `isCutAllowedForMultiEdge(layerIndex)`: whether the cut before `layerIndex` is in `(0,
longestPath)`, not forbidden by `WRAPPING_VALIDIFY_FORBIDDEN_INDICES`, and not adjacent to an
edge-label dummy layer. -/
def isCutAllowedForMultiEdge (gs : GraphStats) (layerIndex : Int) : Bool :=
  if layerIndex <= 0 then false else gs.cutsAllowedForMultiEdge.getD layerIndex.toNat false

/-- `isCutAllowedForWrapping(layerIndex)`: checks whether a cut is allowed for the graph's
configured `WRAPPING_STRATEGY` (`isCutAllowedForMultiEdge` for `MULTI_EDGE`, `isCutAllowed`
otherwise). -/
def isCutAllowedForWrapping (gs : GraphStats) (layerIndex : Int) : Bool :=
  if gs.wrappingStrategy == .multiEdge then gs.isCutAllowedForMultiEdge layerIndex
  else gs.isCutAllowed layerIndex

end GraphStats

end Elk.Alg.Layered.Intermediate.Wrapping
