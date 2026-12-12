import Elk.Core.Math.ElkRectangle
import Elk.Core.Exceptions
import Elk.Alg.RectPacking.Util.BlockRow
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.rectpacking.util.Block`

Port of `util/block.rs` (elk-rs). The block data lives in the `RectPackingArena`
(`Elk.Alg.RectPacking.Util.RectPackingArena`); the methods take a `BlockId`. Every mutating
method that notifies the parent row in Rust (`notify_parent`) does so here, with the Rust
`RefCell` semantics described in the arena module.

The query methods that work on a clone in Rust (`height_for_target_width`,
`place_rects_in_width_height`) are `placeRectsInInternal` on a `Block` value with
`placeRects := false`, which neither moves rectangles nor notifies.

Java semantics (elk-rs differed): `setLocation` moves the block rows by `row.x + x - this.x`
(evaluation order; elk-rs `row.x + (x - self.x)`); `adjustSizeAfterRemove` (and `resetBlock`) of a
block without children computes `averageHeight = 0/0 - …` (NaN; elk-rs kept the old value);
`addChildInNewRow` reads the last block row (`IndexOutOfBoundsException` without rows; elk-rs
started at the block's y); `Math.min`/`Math.max`.
-/

namespace Elk.Alg.RectPacking.Util

open Elk.Graph Elk.Core.Util Elk.Core.Math
open RectPackingM

namespace Block

/-- `Block::new(x, y, parent_row, node_node_spacing)`. -/
def new (x y : Float) (parentRow : RectRowId) (nodeNodeSpacing : Float) : Block :=
  { x, y, parentRow := some parentRow, nodeNodeSpacing }

/-- `Rc::new(RefCell::new(Block::new(x, y, parent_row, node_node_spacing)))`. -/
def create (x y : Float) (parentRow : RectRowId) (nodeNodeSpacing : Float) : RectPackingM BlockId :=
  addBlock (new x y parentRow nodeNodeSpacing)

/-- `lastRow()` / `getLastRow()`: `this.rows.get(rows.size() - 1)`; a block without rows throws Java's
`IndexOutOfBoundsException` (`Index -1 out of bounds for length 0`). Only `addChildInNewRow` and the
rectangle placement of the compaction (`InitialPlacement.placeRectInBlock`) call it, after rows
exist, or on blocks that still hold rectangles (rows are dropped only together with their last
rectangle), so the throw is a guard: none of 3,184 random rectpacking graphs (sizes including 0 and
negative, `aspectRatio`, compaction, width approximation and packing strategy options, `inNewRow`)
reached it in Java 0.12.2. -/
def lastRow (blk : Block) : RectPackingM BlockRow := do
  let some r := blk.rows.back?
    | Elk.Core.throwJava Elk.Core.indexOutOfBoundsExceptionClass "Index -1 out of bounds for length 0"
  return r

/-- `adjust_size_add(rect)`. -/
private def adjustSizeAdd (b : BlockId) (rect : NodeId) : RectPackingM Unit := do
  let n ← ElkM.getNode rect
  let rectWidth := n.width
  let rectHeight := n.height
  -- Java `getLastRow().getWidth()` (first statement of `adjustSizeAdd`)
  let lastRowWidth := (← lastRow (← getBlock b)).width
  modifyBlock b fun blk => Id.run do
    let spacing := if blk.children.size == 1 then fl0p0 else blk.nodeNodeSpacing
    let mut blk := blk
    blk := { blk with smallestRectWidth := javaMin blk.smallestRectWidth rectWidth }
    blk := { blk with width := javaMax blk.width lastRowWidth }
    blk := { blk with minWidth := javaMax blk.minWidth (rectWidth + spacing) }
    blk := { blk with smallestRectHeight := javaMin blk.smallestRectHeight rectHeight }
    blk := { blk with maxHeight := blk.maxHeight + (rectHeight + spacing) }
    blk := { blk with minHeight := javaMax blk.minHeight rectHeight }
    let mut totalHeight : Float :=
      if !blk.rows.isEmpty then (blk.rows.size - 1).toFloat * blk.nodeNodeSpacing else fl0p0
    for row in blk.rows do
      totalHeight := totalHeight + row.height
    blk := { blk with height := totalHeight }
    let childCount := blk.children.size.toFloat
    if childCount > fl0p0 then
      blk := { blk with averageHeight :=
        blk.maxHeight / childCount - blk.nodeNodeSpacing * ((childCount - fl1p0) / childCount) }
    return blk
  notifyParent b

/-- `add_child(rect)`: appends the rectangle to the last block row (creating the first row at the
block position if there is none). -/
def addChild (b : BlockId) (rect : NodeId) : RectPackingM Unit := do
  let blk ← getBlock b
  let mut rows := blk.rows
  if rows.isEmpty then
    rows := rows.push (BlockRow.new blk.x blk.y blk.nodeNodeSpacing)
  let some lastRow := rows.back?
    | Elk.Core.throwJava Elk.Core.indexOutOfBoundsExceptionClass "Index -1 out of bounds for length 0"
  let last ← BlockRow.addRectangle lastRow rect
  rows := rows.set! (rows.size - 1) last
  setBlock b { blk with children := blk.children.push rect, rows }
  adjustSizeAdd b rect

/-- `addChildInNewRow(rect)`: starts a new block row below the last one (`getLastRow()`: Java's
`IndexOutOfBoundsException` if the block has no row). -/
def addChildInNewRow (b : BlockId) (rect : NodeId) : RectPackingM Unit := do
  let blk ← getBlock b
  let some lastRow := blk.rows.back?
    | Elk.Core.throwJava Elk.Core.indexOutOfBoundsExceptionClass "Index -1 out of bounds for length 0"
  let lastRowY := lastRow.y + lastRow.height + blk.nodeNodeSpacing
  let row ← BlockRow.addRectangle (BlockRow.new blk.x lastRowY blk.nodeNodeSpacing) rect
  setBlock b { blk with children := blk.children.push rect, rows := blk.rows.push row }
  adjustSizeAdd b rect

/-- `adjust_size_after_remove()`: drops empty rows, recomputes width/height from the rows (the
spacing is added for every row with index > 0 of the original row list) and the
min/max/smallest values from the children. -/
private def adjustSizeAfterRemove (b : BlockId) : RectPackingM Unit := do
  let blk ← getBlock b
  let mut newWidth : Float := fl0p0
  let mut newHeight : Float := fl0p0
  let mut kept : Array BlockRow := #[]
  let mut index := 0
  for row in blk.rows do
    if row.rects.isEmpty then
      pure ()
    else
      newWidth := javaMax newWidth row.width
      newHeight := newHeight + (row.height + (if index > 0 then blk.nodeNodeSpacing else fl0p0))
      kept := kept.push row
    index := index + 1
  let mut minWidth : Float := fl0p0
  let mut minHeight : Float := fl0p0
  let mut maxHeight : Float := fl0p0
  let mut smallestRectHeight := Float.posInf
  let mut smallestRectWidth := Float.posInf
  for rect in blk.children do
    let n ← ElkM.getNode rect
    smallestRectWidth := javaMin smallestRectWidth n.width
    minWidth := javaMax minWidth n.width
    minHeight := javaMax minHeight n.height
    smallestRectHeight := javaMin smallestRectHeight n.height
    maxHeight := maxHeight + (n.height + blk.nodeNodeSpacing)
  let childCount := blk.children.size.toFloat
  -- Java computes it for an empty block too (`0 / 0`: NaN)
  let averageHeight :=
    maxHeight / childCount - blk.nodeNodeSpacing * ((childCount - fl1p0) / childCount)
  setBlock b { blk with rows := kept, height := newHeight, width := newWidth, minWidth, minHeight,
                        maxHeight, smallestRectHeight, smallestRectWidth, averageHeight }
  notifyParent b

/-- `remove_child(rect)`: removes the rectangle from the children and from the first block row
containing it (re-placing that row and dropping it if it became empty). -/
def removeChild (b : BlockId) (rect : NodeId) : RectPackingM Unit := do
  let blk ← getBlock b
  let mut rows := blk.rows
  let mut rowIndex : Option Nat := none
  for i in [0:rows.size] do
    if rows[i]!.rects.contains rect then
      let row ← BlockRow.removeRectangle rows[i]! rect true
      rows := rows.set! i row
      if row.rects.isEmpty then rowIndex := some i
      break
  if let some i := rowIndex then rows := rows.eraseIdx! i
  setBlock b { blk with children := blk.children.filter (· != rect), rows }
  adjustSizeAfterRemove b

/-- The row update of `set_location`: Java `row.getX() + xCoord - this.x` (left to right; elk-rs
`row.x + (x - self.x)`). Out of line so that `Array.map` reuses the exclusive rows in place (an
inlined record update allocates every row anew, PLAN 7.1 item 59). -/
@[noinline] private def moveRow (x y oldX oldY : Float) (row : BlockRow) : BlockRow :=
  { row with x := row.x + x - oldX, y := row.y + y - oldY }

/-- `set_location(x, y)`: moves the rectangles and the block rows by the position change. -/
def setLocation (b : BlockId) (x y : Float) : RectPackingM Unit := do
  let blk ← getBlock b
  let oldX := blk.x
  let oldY := blk.y
  let xChange := x - oldX
  let yChange := y - oldY
  for rect in blk.children do
    ElkM.modifyNode rect fun n => { n with x := n.x + xChange, y := n.y + yChange }
  -- the rows are taken out of the (exclusive) block so that they are updated in place
  modifyBlock b fun blk =>
    let rows := blk.rows
    let blk := { blk with rows := #[] }
    { blk with rows := rows.map (moveRow x y oldX oldY), x, y }

/-- The size loop of `place_rects_in_internal` without placing (tail recursive, unboxed state):
the final `(current_width, current_height)`. -/
private def boundsLoop (g : ElkGraph) (children : Array NodeId) (nns width : Float) (i index : Nat)
    (currentX currentWidth currentHeight maxHeightInRow widthInRow : Float) : Float × Float :=
  if h : i < children.size then
    let n := g.node children[i]
    let rectWidth := n.width
    let rectHeight := n.height
    let newRow := currentX + rectWidth + (if index > 0 then nns else fl0p0) > width && maxHeightInRow > fl0p0
    let currentX := if newRow then fl0p0 else currentX
    let currentWidth := if newRow then javaMax currentWidth widthInRow else currentWidth
    let currentHeight := if newRow then currentHeight + (maxHeightInRow + nns) else currentHeight
    let maxHeightInRow := if newRow then fl0p0 else maxHeightInRow
    let widthInRow := if newRow then fl0p0 else widthInRow
    let index := if newRow then 0 else index
    let spacing := if index > 0 then nns else fl0p0
    boundsLoop g children nns width (i + 1) (index + 1) (currentX + (rectWidth + spacing))
      currentWidth currentHeight (javaMax maxHeightInRow rectHeight) (widthInRow + (rectWidth + spacing))
  else (javaMax currentWidth widthInRow, currentHeight + maxHeightInRow)
  termination_by children.size - i

/-- Result of `placeLoop`. -/
private structure PlaceResult where
  graph : ElkGraph
  rows : Array BlockRow
  currentWidth : Float
  currentHeight : Float

/-- The placing loop of `place_rects_in_internal` on the (uniquely owned) graph: moves the
rectangles like `BlockRow.addRectangle` and builds the block rows (tail recursive, unboxed
state). -/
private def placeLoop (g : ElkGraph) (children : Array NodeId) (bx nns width : Float)
    (rows : Array BlockRow) (row : Nat) (i index : Nat)
    (currentX currentY currentWidth currentHeight maxHeightInRow widthInRow : Float) : PlaceResult :=
  if h : i < children.size then
    let rect := children[i]
    let n := g.node rect
    let rectWidth := n.width
    let rectHeight := n.height
    let newRow := currentX + rectWidth + (if index > 0 then nns else fl0p0) > width && maxHeightInRow > fl0p0
    let currentX := if newRow then fl0p0 else currentX
    let currentY := if newRow then currentY + (maxHeightInRow + nns) else currentY
    let currentWidth := if newRow then javaMax currentWidth widthInRow else currentWidth
    let currentHeight := if newRow then currentHeight + (maxHeightInRow + nns) else currentHeight
    let maxHeightInRow := if newRow then fl0p0 else maxHeightInRow
    let widthInRow := if newRow then fl0p0 else widthInRow
    let row := if newRow then row + 1 else row
    let rows := if newRow then rows.push (BlockRow.new bx currentY nns) else rows
    let index := if newRow then 0 else index
    let spacing := if index > 0 then nns else fl0p0
    let widthInRow := widthInRow + (rectWidth + spacing)
    let maxHeightInRow := javaMax maxHeightInRow rectHeight
    -- `BlockRow.addRectangle rows[row] rect`
    let (g, rows) :=
      if row < rows.size then
        let r := rows[row]!
        let offset := if r.rects.isEmpty then fl0p0 else r.nodeNodeSpacing
        let rx := r.x + r.width + offset
        let ry := r.y
        let g := g.modifyNode rect fun n => { n with x := rx, y := ry }
        let rows := rows.modify row fun r =>
          { r with height := javaMax r.height rectHeight, width := r.width + (rectWidth + offset),
                   rects := r.rects.push rect }
        (g, rows)
      else (g, rows)
    placeLoop g children bx nns width rows row (i + 1) (index + 1) (currentX + (rectWidth + spacing))
      currentY currentWidth currentHeight maxHeightInRow widthInRow
  else
    { graph := g, rows, currentWidth := javaMax currentWidth widthInRow,
      currentHeight := currentHeight + maxHeightInRow }
  termination_by children.size - i

/-- `place_rects_in_internal(width, place_rects)` on a block value: lays the children out in
rows of at most `width` (a new row starts when the next rectangle would exceed the width and the
current row is not empty). With `placeRects` the rectangles are moved, the block rows rebuilt and
the block's width/height set (the caller stores the block and notifies the parent row); without,
nothing changes. Returns the updated block and the bounds `(x, y, width, height)`. -/
def placeRectsInInternal (blk : Block) (width : Float) (placeRects : Bool) : ElkM (Block × ElkRectangle) := do
  let nns := blk.nodeNodeSpacing
  if placeRects then
    let (rows, currentWidth, currentHeight) ← modifyGet fun g =>
      let ⟨g, rows, currentWidth, currentHeight⟩ := placeLoop g blk.children blk.x nns width
        #[BlockRow.new blk.x blk.y nns] 0 0 0 0.0 blk.y 0.0 0.0 0.0 0.0
      ((rows, currentWidth, currentHeight), g)
    let blk := { blk with rows, width := currentWidth, height := currentHeight }
    return (blk, ElkRectangle.ofValues blk.x blk.y currentWidth currentHeight)
  else
    let (currentWidth, currentHeight) := boundsLoop (← get) blk.children nns width 0 0 0.0 0.0 0.0 0.0 0.0
    return (blk, ElkRectangle.ofValues blk.x blk.y currentWidth currentHeight)

/-- `place_rects_in_width_height(width, height, false)`: whether the children fit into
`width × height` (computed on a copy, nothing moves). -/
def fitsInWidthHeight (blk : Block) (width height : Float) : ElkM Bool := do
  let (_, bounds) ← placeRectsInInternal blk width false
  return bounds.width <= width && bounds.height <= height

/-- The size `(width, height)` of the children of the block value laid out in `width` (the bounds
of `place_rects_in_internal(width, false)`, nothing moves). -/
@[inline] def boundsIn (g : ElkGraph) (blk : Block) (width : Float) : Float × Float :=
  boundsLoop g blk.children blk.nodeNodeSpacing width 0 0 fl0p0 fl0p0 fl0p0 fl0p0 fl0p0

/-- The binary search loop of `width_for_target_height` (pure, on the graph value: the layout of a
copy moves nothing). -/
private partial def searchWidth (g : ElkGraph) (blk : Block) (height upperBound lowerBound viableWidth
    newWidth : Float) : Float :=
  if lowerBound + fl1p0 < upperBound then
    let (w, h) := boundsIn g blk newWidth
    if w <= newWidth && h <= height then
      searchWidth g blk height newWidth lowerBound newWidth ((newWidth - lowerBound) / fl2p0 + lowerBound)
    else
      searchWidth g blk height upperBound newWidth viableWidth ((upperBound - newWidth) / fl2p0 + newWidth)
  else viableWidth

/-- `width_for_target_height(height)`: the smallest width (binary search between `minWidth` and
`width`, step > 1) for which the children fit into the height. -/
def widthForTargetHeight (b : BlockId) (height : Float) : RectPackingM Float := do
  let blk ← getBlock b
  if blk.maxHeight <= height then return blk.minWidth
  let g ← getThe ElkGraph
  let (w, h) := boundsIn g blk blk.minWidth
  if w <= blk.minWidth && h <= height then return blk.minWidth
  let upperBound := blk.width
  let lowerBound := blk.minWidth
  return searchWidth g blk height upperBound lowerBound blk.width
    ((upperBound - lowerBound) / 2.0 + lowerBound)

/-- `height_for_target_width(width)`: the height of the children laid out in `width` (on a copy). -/
def heightForTargetWidth (b : BlockId) (width : Float) : RectPackingM Float := do
  let (_, bounds) ← placeRectsInInternal (← getBlock b) width false
  return bounds.height

/-- Places the rectangles in `width`, stores the block and notifies the parent row. -/
private def placeRectsInStore (b : BlockId) (width : Float) : RectPackingM ElkRectangle := do
  let (blk, bounds) ← placeRectsInInternal (← getBlock b) width true
  setBlock b blk
  notifyParent b
  return bounds

/-- `place_rects_in_width_height_public(width, height)`: places the rectangles in `width` and
returns whether they fit into `width × height`. -/
def placeRectsInWidthHeightPublic (b : BlockId) (width height : Float) : RectPackingM Bool := do
  let bounds ← placeRectsInStore b width
  return bounds.width <= width && bounds.height <= height

/-- `place_rects_in(width)`: places the rectangles in `width`; `true` if the size changed. -/
def placeRectsIn (b : BlockId) (width : Float) : RectPackingM Bool := do
  let blk ← getBlock b
  let oldWidth := blk.width
  let oldHeight := blk.height
  let bounds ← placeRectsInStore b width
  return bounds.width != oldWidth || bounds.height != oldHeight

/-- `expand(additional_width_per_block, additional_height_for_block)`: grows the block and
expands every block row to the new width with an equal share of the additional height. -/
def expand (b : BlockId) (additionalWidthPerBlock additionalHeightForBlock : Float) : RectPackingM Unit := do
  let blk ← getBlock b
  let widthForRow := blk.width + additionalWidthPerBlock
  let additionalHeightForRow := additionalHeightForBlock / blk.rows.size.toFloat
  let mut rows := blk.rows
  for index in [0:rows.size] do
    let row ← BlockRow.expand rows[index]! widthForRow additionalHeightForRow index
    rows := rows.set! index row
  setBlock b { blk with width := blk.width + additionalWidthPerBlock,
                        height := blk.height + additionalHeightForBlock, rows }

/-- `reset_block()` (`adjust_size_after_remove`). -/
def resetBlock (b : BlockId) : RectPackingM Unit := adjustSizeAfterRemove b

/-- `getLastRowNewX()`: the right end of the last block row. -/
def lastRowNewX (blk : Block) : RectPackingM Float := do
  let r ← lastRow blk
  return r.x + r.width

/-- `getLastRowY()`. -/
def lastRowY (blk : Block) : RectPackingM Float := return (← lastRow blk).y

/-- `set_width(width)`. -/
def setWidth (b : BlockId) (width : Float) : RectPackingM Unit := modifyBlock b fun x => { x with width }
/-- `set_height(height)`. -/
def setHeight (b : BlockId) (height : Float) : RectPackingM Unit := modifyBlock b fun x => { x with height }
/-- `set_parent_row(parent_row)`. -/
def setParentRow (b : BlockId) (row : RectRowId) : RectPackingM Unit :=
  modifyBlock b fun x => { x with parentRow := some row }
/-- `set_stack(stack)`. -/
def setStack (b : BlockId) (stack : Option BlockStackId) : RectPackingM Unit :=
  modifyBlock b fun x => { x with stack }
/-- `set_fixed(fixed)`. -/
def setFixed (b : BlockId) (fixed : Bool) : RectPackingM Unit := modifyBlock b fun x => { x with fixed }
/-- `set_position_fixed(position_fixed)`. -/
def setPositionFixed (b : BlockId) (positionFixed : Bool) : RectPackingM Unit :=
  modifyBlock b fun x => { x with positionFixed }
/-- `set_smallest_rect_width(value)`. -/
def setSmallestRectWidth (b : BlockId) (value : Float) : RectPackingM Unit :=
  modifyBlock b fun x => { x with smallestRectWidth := value }

end Block

end Elk.Alg.RectPacking.Util
