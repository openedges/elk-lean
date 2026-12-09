import Elk.Alg.Common.NodeSpacing.CellSystem.ContainerCell
/-!
# `org.eclipse.elk.alg.common.nodespacing.cellsystem.GridContainerCell`

A container that lays out its children in a 3×3 grid, either in tabular mode (column widths
locked across rows) or not (elk-rs `cellsystem::GridContainerCell`). The algorithms take the
recursive child measure as a callback (see `ContainerCell.lean`); use the dispatching
`CellArena.minimumWidth` / `CellArena.layoutChildrenHorizontally` etc. from `CellDispatch.lean`.

Faithfully reproduced quirks (Java and elk-rs agree):
* `applyWidthToColumn` / `applyHeightToRow` apply to every cell of the column/row, so in
  non-tabular mode the widths of the last row (`END`) end up on all rows.
* Neither `layoutChildrenHorizontally` nor `layoutChildrenVertically` recurses into children.

Like Java (and unlike elk-rs, which passes a copy of its `[f64; 3]` to every row): in tabular mode
the same column widths go to `applyWidthsToRow` for every row and that method updates them in
place (gap added to the outer widths, center width enlarged), so later rows see accumulated gaps.
-/
namespace Elk.Alg.Common.NodeSpacing.CellSystem

open Elk Elk.Core.Math Elk.Core.Util

namespace CellArena

variable {L : Type}

/-- `new GridContainerCell(tabular, symmetrical, gap)`: nine empty slots. -/
def createGrid (a : CellArena L) (tabular symmetrical : Bool) (gap : Float) : CellArena L × CellId :=
  a.add { kind := .grid { tabular := tabular, symmetrical := symmetrical, gap := gap } }

/-- The grid data of a grid cell (`none` for other kinds). -/
@[inline] def gridData? (a : CellArena L) (id : CellId) : Option GridCellData :=
  match (a.get id).kind with
  | .grid d => some d
  | _ => none

/-- Updates the grid data of a grid cell (ignored for other kinds). -/
@[inline] def modifyGridData (a : CellArena L) (id : CellId) (f : GridCellData → GridCellData) : CellArena L :=
  a.modify id fun c =>
    match c.kind with
    | .grid d => { c with kind := .grid (f d) }
    | _ => c

/-- Reads inline grid slot `(row, col)` (`NONE_CELL` = empty). -/
@[inline] private def getGridSlot (d : GridCellData) (row col : ContainerArea) : UInt32 :=
  match row, col with
  | .begin, .begin => d.c00
  | .begin, .center => d.c01
  | .begin, .«end» => d.c02
  | .center, .begin => d.c10
  | .center, .center => d.c11
  | .center, .«end» => d.c12
  | .«end», .begin => d.c20
  | .«end», .center => d.c21
  | .«end», .«end» => d.c22

/-- Whether any of the nine grid slots is occupied. -/
@[inline] private def anyGridSlot (d : GridCellData) : Bool :=
  d.c00 != NONE_CELL || d.c01 != NONE_CELL || d.c02 != NONE_CELL ||
  d.c10 != NONE_CELL || d.c11 != NONE_CELL || d.c12 != NONE_CELL ||
  d.c20 != NONE_CELL || d.c21 != NONE_CELL || d.c22 != NONE_CELL

/-- `GridContainerCell.getCell(row, col)` (`none` for an empty slot or a non-grid cell). -/
@[inline] def getGridCell (a : CellArena L) (id : CellId) (row col : ContainerArea) : Option CellId :=
  match a.gridData? id with
  | some d => if !d.hasAnyCell then none else u32ToOptCell (getGridSlot d row col)
  | none => none

/-- `GridContainerCell.setCell(row, col, cell)` (`none` clears the slot). -/
@[inline] def setGridCell (a : CellArena L) (id : CellId) (row col : ContainerArea) (cell : Option CellId) : CellArena L :=
  let u := optCellToU32 cell
  a.modifyGridData id fun d =>
    let d := match row, col with
      | .begin, .begin => { d with c00 := u }
      | .begin, .center => { d with c01 := u }
      | .begin, .«end» => { d with c02 := u }
      | .center, .begin => { d with c10 := u }
      | .center, .center => { d with c11 := u }
      | .center, .«end» => { d with c12 := u }
      | .«end», .begin => { d with c20 := u }
      | .«end», .center => { d with c21 := u }
      | .«end», .«end» => { d with c22 := u }
    { d with hasAnyCell := if u != NONE_CELL then true else anyGridSlot d }

/-- `GridContainerCell.setCenterCellMinimumSize(minimumSize)`. -/
def setCenterCellMinimumSize (a : CellArena L) (id : CellId) (minimumSize : KVector) : CellArena L :=
  a.modifyGridData id fun d => { d with centerCellMinimumSize := some minimumSize }

/-- `GridContainerCell.setOnlyCenterCellContributesToMinimumSize(contribution)`. -/
def setOnlyCenterCellContributesToMinimumSize (a : CellArena L) (id : CellId) (b : Bool) : CellArena L :=
  a.modifyGridData id fun d => { d with onlyCenterCellContributes := b }

/-- `GridContainerCell.getCenterCellRectangle()`: the area left free by the outer rows and
columns, valid once both `layoutChildren*` ran (zero rectangle for non-grid cells). -/
@[inline] def centerCellRectangle (a : CellArena L) (id : CellId) : ElkRectangle :=
  match a.gridData? id with
  | some d => d.centerCellRect
  | none => {}

end CellArena

namespace GridContainerCell

variable {L : Type}

/-! The measures and layouts below are `@[inline]` for the same reason as those of
`StripContainerCell`: instantiated by `CellDispatch`, the child measures become direct calls and
the per-row/column values stay unboxed (`Sizes3`). Rows and columns are visited in `BEGIN`,
`CENTER`, `END` order like the Java loops (a grid always has nine slots). -/

/-- Child at `(row, col)` given as slot indices (`NONE_CELL` = empty). -/
@[inline] private def slot (d : GridCellData) (row col : Nat) : UInt32 :=
  match row, col with
  | 0, 0 => d.c00
  | 0, 1 => d.c01
  | 0, 2 => d.c02
  | 1, 0 => d.c10
  | 1, 1 => d.c11
  | 1, 2 => d.c12
  | 2, 0 => d.c20
  | 2, 1 => d.c21
  | _, _ => d.c22

/-- `GridContainerCell.minWidthOfColumn(column, row, respectContributionFlag)`: the maximum
minimum width of the column (slot index `column`) over all rows (`row = none`) or of the given
row's cell; the center column also respects the center cell minimum size. -/
@[inline] def minWidthOfColumn (a : CellArena L) (minWidth : CellMeasure L) (d : GridCellData) (column : Nat)
    (row : Option ContainerArea) (respectContributionFlag : Bool) : Float :=
  let maxMinWidth := match row with
    | none =>
      let w := javaMax cellZero (a.minWidthOfSlot minWidth (slot d 0 column) respectContributionFlag)
      let w := javaMax w (a.minWidthOfSlot minWidth (slot d 1 column) respectContributionFlag)
      javaMax w (a.minWidthOfSlot minWidth (slot d 2 column) respectContributionFlag)
    | some r => a.minWidthOfSlot minWidth (slot d r.index column) respectContributionFlag
  if column == 1 then
    match d.centerCellMinimumSize with
    | some minSize => javaMax maxMinWidth minSize.x
    | none => maxMinWidth
  else maxMinWidth

/-- `GridContainerCell.minColumnWidths(row, respectContributionFlag)` with symmetry applied. -/
@[inline] def minColumnWidths (a : CellArena L) (minWidth : CellMeasure L) (d : GridCellData)
    (row : Option ContainerArea) (respectContributionFlag : Bool) : Sizes3 :=
  Sizes3.symmetrize d.symmetrical
    ⟨minWidthOfColumn a minWidth d 0 row respectContributionFlag,
     minWidthOfColumn a minWidth d 1 row respectContributionFlag,
     minWidthOfColumn a minWidth d 2 row respectContributionFlag⟩

/-- `GridContainerCell.minHeightOfRow(row, respectContributionFlag)` (row slot index `row`). -/
@[inline] def minHeightOfRow (a : CellArena L) (minHeight : CellMeasure L) (d : GridCellData) (row : Nat)
    (respectContributionFlag : Bool) : Float :=
  let h := javaMax cellZero (a.minHeightOfSlot minHeight (slot d row 0) respectContributionFlag)
  let h := javaMax h (a.minHeightOfSlot minHeight (slot d row 1) respectContributionFlag)
  let maxMinHeight := javaMax h (a.minHeightOfSlot minHeight (slot d row 2) respectContributionFlag)
  if row == 1 then
    match d.centerCellMinimumSize with
    | some minSize => javaMax maxMinHeight minSize.y
    | none => maxMinHeight
  else maxMinHeight

/-- `GridContainerCell.minRowHeights(respectContributionFlag)` with symmetry applied. -/
@[inline] def minRowHeights (a : CellArena L) (minHeight : CellMeasure L) (d : GridCellData)
    (respectContributionFlag : Bool) : Sizes3 :=
  Sizes3.symmetrize d.symmetrical
    ⟨minHeightOfRow a minHeight d 0 respectContributionFlag,
     minHeightOfRow a minHeight d 1 respectContributionFlag,
     minHeightOfRow a minHeight d 2 respectContributionFlag⟩

/-- `GridContainerCell.sumWithGaps(values)`: sum of the positive values plus `gap` between each
pair of them. -/
@[inline] def sumWithGaps (d : GridCellData) (values : Sizes3) : Float :=
  values.sumActive d.gap

/-- `GridContainerCell.getMinimumWidth()`. -/
@[specialize] def minimumWidth (a : CellArena L) (minWidth : CellMeasure L) (padding : ElkPadding) (d : GridCellData) :
    Float :=
  if !d.hasAnyCell then
    let width := match d.centerCellMinimumSize with
      | some minSize => if d.onlyCenterCellContributes then minSize.x else javaMax cellZero minSize.x
      | none => cellZero
    if width > cellZero then width + padding.left + padding.right else cellZero
  else
    let width :=
      if d.onlyCenterCellContributes then
        -- Check if an explicit minimum size for the center cell was set
        match d.centerCellMinimumSize with
        | some minSize => minSize.x
        | none =>
          if d.c11 == NONE_CELL then cellZero else minWidth a ⟨d.c11.toNat⟩
      else if d.tabular then
        -- Use aggregated widths
        sumWithGaps d (minColumnWidths a minWidth d none true)
      else
        -- Use maximum width over each row
        let w := javaMax cellZero (sumWithGaps d (minColumnWidths a minWidth d (some .begin) true))
        let w := javaMax w (sumWithGaps d (minColumnWidths a minWidth d (some .center) true))
        javaMax w (sumWithGaps d (minColumnWidths a minWidth d (some .«end») true))
    if width > cellZero then width + padding.left + padding.right else cellZero

/-- `GridContainerCell.getMinimumHeight()`. -/
@[specialize] def minimumHeight (a : CellArena L) (minHeight : CellMeasure L) (padding : ElkPadding) (d : GridCellData) :
    Float :=
  if !d.hasAnyCell then
    let height := match d.centerCellMinimumSize with
      | some minSize => if d.onlyCenterCellContributes then minSize.y else javaMax cellZero minSize.y
      | none => cellZero
    if height > cellZero then height + padding.top + padding.bottom else cellZero
  else
    let height :=
      if d.onlyCenterCellContributes then
        match d.centerCellMinimumSize with
        | some minSize => minSize.y
        | none =>
          if d.c11 == NONE_CELL then cellZero else minHeight a ⟨d.c11.toNat⟩
      else
        -- Minimum height of the different rows (independent of tabular mode)
        sumWithGaps d (minRowHeights a minHeight d true)
    if height > cellZero then height + padding.top + padding.bottom else cellZero

/-- `GridContainerCell.applyWidthToColumn(column, x, colWidths)`: every cell of the column. -/
@[inline] def applyWidthToColumn (a : CellArena L) (d : GridCellData) (column : Nat) (x width : Float) :
    CellArena L :=
  let a := a.applyHorizontalSlot (slot d 0 column) x width
  let a := a.applyHorizontalSlot (slot d 1 column) x width
  a.applyHorizontalSlot (slot d 2 column) x width

/-- `GridContainerCell.applyHeightToRow(row, y, rowHeights)`: every cell of the row. -/
@[inline] def applyHeightToRow (a : CellArena L) (d : GridCellData) (row : Nat) (y height : Float) :
    CellArena L :=
  let a := a.applyVerticalSlot (slot d row 0) y height
  let a := a.applyVerticalSlot (slot d row 1) y height
  a.applyVerticalSlot (slot d row 2) y height

/-- `GridContainerCell.applyWidthsToRow(row, colWidths)`: horizontal coordinates for the columns
(applied to all cells of each column); for the center row also the x/width of the center cell
rectangle. The three column widths are passed unboxed; like Java, which updates its `colWidths`
array in place (the outer widths get the gap added when positive, the center width is raised to the
free content area width), the updated widths are returned with the arena. -/
def applyWidthsToRowW (a : CellArena L) (id : CellId) (d : GridCellData) (row : ContainerArea)
    (colWidth0 colWidth1 colWidth2 : Float) : CellArena L × Float × Float × Float := Id.run do
  let cellRectangle := a.cellRectangle id
  let cellPadding := a.padding id
  let mut w0 := colWidth0
  let mut w1 := colWidth1
  let mut w2 := colWidth2
  let mut a := a
  -- Left column is left-aligned with our content area, right column is right-aligned
  a := applyWidthToColumn a d 0 (cellRectangle.x + cellPadding.left) w0
  a := applyWidthToColumn a d 2 (cellRectangle.x + cellRectangle.width - cellPadding.right - w2) w2
  -- Size of the content area and size of the available space in the content area
  let mut freeContentAreaWidth := cellRectangle.width - cellPadding.left - cellPadding.right
  if w0 > cellZero then
    w0 := w0 + d.gap
    freeContentAreaWidth := freeContentAreaWidth - w0
  if w2 > cellZero then
    w2 := w2 + d.gap
    freeContentAreaWidth := freeContentAreaWidth - w2
  -- Compute how wide the center cell can be
  let centerWidth := javaMax cellZero freeContentAreaWidth
  -- If the available space is larger than the current size of the center cell, enlarge it
  w1 := javaMax w1 freeContentAreaWidth
  -- Place the center cell, possibly enlarging it in the process
  a := applyWidthToColumn a d 1
    (cellRectangle.x + cellPadding.left + w0 - (w1 - freeContentAreaWidth) / cellTwo) w1
  -- If this is the center row, remember the center cell's data for the center cell rectangle
  if row == .center then
    let x := cellRectangle.x + cellPadding.left + (centerWidth - freeContentAreaWidth) / cellTwo
    a := a.modifyGridData id fun g =>
      { g with centerCellRect := { g.centerCellRect with width := centerWidth, x := x } }
  return (a, w0, w1, w2)

/-- `GridContainerCell.applyWidthsToRow(row, colWidths)` without the updated widths. -/
@[inline] def applyWidthsToRow (a : CellArena L) (id : CellId) (d : GridCellData) (row : ContainerArea)
    (colWidth0 colWidth1 colWidth2 : Float) : CellArena L :=
  (applyWidthsToRowW a id d row colWidth0 colWidth1 colWidth2).1

/-- `GridContainerCell.layoutChildrenHorizontally()`: column widths for all rows at once
(tabular) or per row; does not recurse into children. -/
@[specialize] def layoutChildrenHorizontally (a : CellArena L) (id : CellId) (minWidth : CellMeasure L) :
    CellArena L :=
  match a.gridData? id with
  | none => a
  | some d =>
    if !d.hasAnyCell then
      let cellRectangle := a.cellRectangle id
      let cellPadding := a.padding id
      let freeContentAreaWidth := cellRectangle.width - cellPadding.left - cellPadding.right
      let centerWidth := javaMax cellZero freeContentAreaWidth
      let x := cellRectangle.x + cellPadding.left + (centerWidth - freeContentAreaWidth) / cellTwo
      a.modifyGridData id fun g =>
        { g with centerCellRect := { g.centerCellRect with width := centerWidth, x := x } }
    else if d.tabular then
      -- Java hands the same `colWidths` array to every row and `applyWidthsToRow` updates it in
      -- place, so the later rows see the widths (gaps added, center enlarged) of the earlier ones
      let w := minColumnWidths a minWidth d none false
      let (a, w0, w1, w2) := applyWidthsToRowW a id d .begin w.v0 w.v1 w.v2
      let (a, w0, w1, w2) := applyWidthsToRowW a id d .center w0 w1 w2
      applyWidthsToRow a id d .«end» w0 w1 w2
    else
      let w := minColumnWidths a minWidth d (some .begin) false
      let a := applyWidthsToRow a id d .begin w.v0 w.v1 w.v2
      let w := minColumnWidths a minWidth d (some .center) false
      let a := applyWidthsToRow a id d .center w.v0 w.v1 w.v2
      let w := minColumnWidths a minWidth d (some .«end») false
      applyWidthsToRow a id d .«end» w.v0 w.v1 w.v2

/-- `GridContainerCell.layoutChildrenVertically()`: row heights and the y/height of the center
cell rectangle; does not recurse into children. -/
@[specialize] def layoutChildrenVertically (a : CellArena L) (id : CellId) (minHeight : CellMeasure L) :
    CellArena L := Id.run do
  let some d := a.gridData? id | return a
  let cellRectangle := a.cellRectangle id
  let cellPadding := a.padding id
  if !d.hasAnyCell then
    let freeContentAreaHeight := cellRectangle.height - cellPadding.top - cellPadding.bottom
    let centerHeight := javaMax cellZero freeContentAreaHeight
    let centerY := cellRectangle.y + cellPadding.top + (centerHeight - freeContentAreaHeight) / cellTwo
    return a.modifyGridData id fun g =>
      { g with centerCellRect := { g.centerCellRect with height := centerHeight, y := centerY } }
  let hs := minRowHeights a minHeight d false
  let mut h0 := hs.v0
  let mut h1 := hs.v1
  let mut h2 := hs.v2
  let mut a := a
  -- Top row is top-aligned with our content area, bottom row is bottom-aligned
  a := applyHeightToRow a d 0 (cellRectangle.y + cellPadding.top) h0
  a := applyHeightToRow a d 2 (cellRectangle.y + cellRectangle.height - cellPadding.bottom - h2) h2
  -- Size of the content area and size of the available space in the content area
  let mut freeContentAreaHeight := cellRectangle.height - cellPadding.top - cellPadding.bottom
  if h0 > cellZero then
    h0 := h0 + d.gap
    freeContentAreaHeight := freeContentAreaHeight - h0
  if h2 > cellZero then
    h2 := h2 + d.gap
    freeContentAreaHeight := freeContentAreaHeight - h2
  -- Compute the center cell rectangle
  let centerHeight := javaMax cellZero freeContentAreaHeight
  let centerY := cellRectangle.y + cellPadding.top + (centerHeight - freeContentAreaHeight) / cellTwo
  a := a.modifyGridData id fun g =>
    { g with centerCellRect := { g.centerCellRect with height := centerHeight, y := centerY } }
  -- If the available space is larger than the current size of the center cell, enlarge it
  h1 := javaMax h1 freeContentAreaHeight
  -- Place the center cell, possibly enlarging it in the process
  a := applyHeightToRow a d 1
    (cellRectangle.y + cellPadding.top + h0 - (h1 - freeContentAreaHeight) / cellTwo) h1
  return a

end GridContainerCell

end Elk.Alg.Common.NodeSpacing.CellSystem
