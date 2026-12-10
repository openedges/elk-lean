import Elk.Core.Data
import Elk.Core.Options
import Elk.Alg.RectPacking.Options.RectPackingOptions
/-!
# `org.eclipse.elk.alg.rectpacking.options.RectPackingMetaDataProvider`

Port of `options/rect_packing_meta_data_provider.rs` (elk-rs), the counterpart of the Java
`RectPackingMetaDataProvider` generated from `RectPacking.melk`. `apply` registers, in the order of
the Rust `apply`: the algorithm `org.eclipse.elk.rectpacking` ("ELK Rectangle Packing"), the
thirteen options, and the option supports (with the algorithm defaults `aspectRatio` 1.3,
`nodeSize.fixedGraphSize` false, `padding` 15, `spacing.nodeNode` 15).

The four ENUM options are registered with their choices and the enum parser like the Java provider,
so their string values from JSON take effect (the Rust `register_option` helper of this plugin never
attaches one, so elk-rs drops the strings; elk-lean followed that before agent OPT).

Rust semantics kept on purpose (they differ from the generated Java provider):
* No category (the algorithm lands in the "Other" backup category), no legacy ids, no option
  dependencies, no upper bounds and no supported graph features. The lower bounds of
  `packing.compaction.iterations` (1), `currentPosition` (-1) and `desiredPosition` (-1) are
  registered as inclusive integer bounds.
* The default of an option is the property default (`property_default_any`).
-/
namespace Elk.Alg.RectPacking.Options

open Elk Elk.Graph Elk.Core.Data Elk.Core.Math Elk.Core.Options

namespace RectPackingMetaDataProvider

/-- `TARGET_PARENTS`. -/
def targetParents : Array LayoutOptionTarget := #[.parents]

/-- `TARGET_NODES`. -/
def targetNodes : Array LayoutOptionTarget := #[.nodes]

/-- `property_default_any`: the default value of a property as a `PropValue`. -/
def propertyDefault {α : Type} [PropCodec α] (property : Property α) : Option PropValue :=
  property.default.map PropCodec.enc

/-- `register_option`: id, type, default value, name, description, targets, visibility, group and
optional (inclusive) lower bound; no parser and no choices. -/
def registerOption {α : Type} [PropCodec α] (r : Registry) (property : Property α)
    (optionType : LayoutOptionType) (name description : String)
    (targets : Array LayoutOptionTarget) (visibility : LayoutOptionVisibility)
    (group : Option String) (lowerBound : Option OptionBound) : Registry :=
  r.registerOption
    { id := property.id, type := optionType, defaultValue := propertyDefault property, name,
      description, targets := EnumSet.of targets, visibility, group := group.getD "",
      lowerBound := lowerBound }

/-- `register_option` for an ENUM option: as `registerOption`, plus the Java enum choices (constant
names in ordinal order) and the enum parser (Java `LayoutOptionData.parseValue` of an `ENUM`). -/
def registerEnumOption {α : Type} [ElkEnum α] (r : Registry) (property : Property α)
    (name description : String) (targets : Array LayoutOptionTarget)
    (visibility : LayoutOptionVisibility) (group : Option String) : Registry :=
  r.registerOption
    { id := property.id, type := .enum, defaultValue := propertyDefault property, name,
      description, targets := EnumSet.of targets, visibility, group := group.getD "",
      choices := LayoutOptionData.enumChoices α, parser := some (LayoutOptionData.enumParser α) }

/-- `register_algorithm`. -/
def registerAlgorithm (r : Registry) : Registry :=
  r.registerAlgorithm
    { id := RectPackingOptions.ALGORITHM_ID
      name := "ELK Rectangle Packing"
      description := "Algorithm for packing of unconnected boxes, i.e. graphs without edges. The given order of the boxes is " ++
        "always preserved and the main reading direction of the boxes is left to right. The algorithm is divided " ++
        "into two phases. One phase approximates the width in which the rectangles can be placed. The next phase " ++
        "places the rectangles in rows using the previously calculated width as bounding width and bundles " ++
        "rectangles with a similar height in blocks. A compaction step reduces the size of the drawing. Finally, " ++
        "the rectangles are expanded to fill their bounding box and eliminate empty unused spaces."
      definingBundleId := some "org.eclipse.elk.alg.rectpacking" }

/-- `register_options`, in the Rust order. -/
def registerOptions (r : Registry) : Registry :=
  let r := registerOption r RectPackingOptions.TRYBOX .boolean
    "Try box layout first" "Whether one should check whether the regions are stackable to see whether box layout would do the job. For example, nodes with the same height are not stackable inside a row. Therefore, box layout will perform better and faster."
    targetParents .advanced none none
  let r := registerOption r RectPackingOptions.CURRENT_POSITION .int
    "Current position of a node in the order of nodes" "The rectangles are ordered. Normally according to their definition the the model. This option specifies the current position of a node."
    targetNodes .visible none (some (OptionBound.atLeastInt (-1)))
  let r := registerOption r RectPackingOptions.DESIRED_POSITION .int
    "Desired index of node" "The rectangles are ordered. Normally according to their definition the the model. This option allows to specify a desired position that has preference over the original position."
    targetNodes .advanced none (some (OptionBound.atLeastInt (-1)))
  let r := registerOption r RectPackingOptions.IN_NEW_ROW .boolean
    "In new Row" "If set to true this node begins in a new row. Consequently this node cannot be moved in a previous layer during compaction. Width approximation does does not take this into account."
    targetNodes .visible none none
  let r := registerOption r RectPackingOptions.ORDER_BY_SIZE .boolean
    "Order nodes by height" "If set to true the nodes will be sorted by their height before computing the layout. The largest node will be in the first position."
    targetParents .visible none none
  let r := registerEnumOption r RectPackingOptions.WIDTH_APPROXIMATION_STRATEGY
    "Width Approximation Strategy" "Strategy for finding an initial width of the drawing."
    targetParents .visible (some "widthApproximation")
  let r := registerOption r RectPackingOptions.WIDTH_APPROXIMATION_TARGET_WIDTH .double
    "Target Width" "Option to place the rectangles in the given target width instead of approximating the width using the desired aspect ratio. The padding is not included in this. Meaning a drawing will have width of targetwidth + horizontal padding."
    targetParents .visible (some "widthApproximation") none
  let r := registerEnumOption r RectPackingOptions.WIDTH_APPROXIMATION_OPTIMIZATION_GOAL
    "Optimization Goal"
    "Optimization goal for approximation of the bounding box given by the first iteration. Determines whether layout is sorted by the maximum scaling, aspect ratio, or area. Depending on the strategy the aspect ratio might be nearly ignored."
    targetParents .visible (some "widthApproximation")
  let r := registerOption r RectPackingOptions.WIDTH_APPROXIMATION_LAST_PLACE_SHIFT .boolean
    "Shift Last Placed." "When placing a rectangle behind or below the last placed rectangle in the first iteration, it is sometimes possible to shift the rectangle further to the left or right, resulting in less whitespace. True (default) enables the shift and false disables it. Disabling the shift produces a greater approximated area by the first iteration and a layout, when using ONLY the first iteration (default not the case), where it is sometimes impossible to implement a size transformation of rectangles that will fill the bounding box and eliminate empty spaces."
    targetParents .visible (some "widthApproximation") none
  let r := registerEnumOption r RectPackingOptions.PACKING_STRATEGY
    "Compaction Strategy" "Strategy for finding an initial placement on nodes."
    targetParents .visible (some "packing")
  let r := registerOption r RectPackingOptions.PACKING_COMPACTION_ROW_HEIGHT_REEVALUATION .boolean
    "Row Height Reevaluation" "During the compaction step the height of a row is normally not changed. If this options is set, the blocks of other rows might be added if they exceed the row height. If this is the case the whole row has to be packed again to be optimal regarding the new row height. This option should, therefore, be used with care since it might be computation heavy."
    targetParents .visible (some "packing.compaction") none
  let r := registerOption r RectPackingOptions.PACKING_COMPACTION_ITERATIONS .int
    "Compaction iterations" "Defines the number of compaction iterations. E.g. if set to 2 the width is initially approximated, then the drawing is compacted and based on the resulting drawing the target width is decreased or increased and a second compaction step is executed and the result compared to the first one. The best run is used based on the scale measure."
    targetParents .visible (some "packing.compaction") (some (OptionBound.atLeastInt 1))
  let r := registerEnumOption r RectPackingOptions.WHITE_SPACE_ELIMINATION_STRATEGY
    "White Space Approximation Strategy" "Strategy for expanding nodes such that whitespace in the parent is eliminated."
    targetParents .visible (some "whiteSpaceElimination")
  r

/-- `register_supports`, in the Rust order. -/
def registerSupports (r : Registry) : Registry :=
  let algo := RectPackingOptions.ALGORITHM_ID
  let r := r.addOptionSupport algo CoreOptions.ASPECT_RATIO.id (propertyDefault RectPackingOptions.ASPECT_RATIO)
  let r := r.addOptionSupport algo CoreOptions.NODE_SIZE_FIXED_GRAPH_SIZE.id (some (.bool false))
  let r := r.addOptionSupport algo CoreOptions.PADDING.id (propertyDefault RectPackingOptions.PADDING)
  let r := r.addOptionSupport algo CoreOptions.SPACING_NODE_NODE.id
    (propertyDefault RectPackingOptions.SPACING_NODE_NODE)
  let r := r.addOptionSupport algo CoreOptions.CONTENT_ALIGNMENT.id none
  let r := r.addOptionSupport algo CoreOptions.NODE_SIZE_CONSTRAINTS.id none
  let r := r.addOptionSupport algo CoreOptions.NODE_SIZE_MINIMUM.id none
  let r := r.addOptionSupport algo CoreOptions.NODE_SIZE_OPTIONS.id none
  let r := r.addOptionSupport algo CoreOptions.NODE_LABELS_PLACEMENT.id none
  let r := r.addOptionSupport algo CoreOptions.OMIT_NODE_MICRO_LAYOUT.id none
  let r := r.addOptionSupport algo CoreOptions.PORT_LABELS_PLACEMENT.id none
  let r := r.addOptionSupport algo RectPackingOptions.WIDTH_APPROXIMATION_OPTIMIZATION_GOAL.id none
  let r := r.addOptionSupport algo RectPackingOptions.WIDTH_APPROXIMATION_LAST_PLACE_SHIFT.id none
  let r := r.addOptionSupport algo RectPackingOptions.WIDTH_APPROXIMATION_TARGET_WIDTH.id none
  let r := r.addOptionSupport algo RectPackingOptions.WIDTH_APPROXIMATION_STRATEGY.id none
  let r := r.addOptionSupport algo RectPackingOptions.PACKING_STRATEGY.id none
  let r := r.addOptionSupport algo RectPackingOptions.PACKING_COMPACTION_ROW_HEIGHT_REEVALUATION.id none
  let r := r.addOptionSupport algo RectPackingOptions.PACKING_COMPACTION_ITERATIONS.id none
  let r := r.addOptionSupport algo RectPackingOptions.WHITE_SPACE_ELIMINATION_STRATEGY.id none
  let r := r.addOptionSupport algo CoreOptions.INTERACTIVE.id none
  let r := r.addOptionSupport algo CoreOptions.INTERACTIVE_LAYOUT.id none
  let r := r.addOptionSupport algo RectPackingOptions.DESIRED_POSITION.id none
  let r := r.addOptionSupport algo RectPackingOptions.CURRENT_POSITION.id none
  let r := r.addOptionSupport algo RectPackingOptions.IN_NEW_ROW.id none
  let r := r.addOptionSupport algo RectPackingOptions.TRYBOX.id none
  r.addOptionSupport algo RectPackingOptions.ORDER_BY_SIZE.id none

/-- `ILayoutMetaDataProvider.apply` of `RectPackingMetaDataProvider`. -/
def metaDataProvider : LayoutMetaDataProvider where
  apply r := registerSupports (registerOptions (registerAlgorithm r))

/-- `LayoutMetaDataService.registerLayoutMetaDataProvider(new RectPackingMetaDataProvider())`.
Not run at module initialisation; `Elk.Alg.RectPacking.Init` installs it as an init hook
(rank 60, the elk-rs registration order). -/
def register : IO Unit := LayoutMetaDataService.registerLayoutMetaDataProvider metaDataProvider

end RectPackingMetaDataProvider

end Elk.Alg.RectPacking.Options
