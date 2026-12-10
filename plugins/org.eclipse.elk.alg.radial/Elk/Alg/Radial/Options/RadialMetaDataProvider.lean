import Elk.Core.Data
import Elk.Core.Options
import Elk.Alg.Radial.Options.RadialOptions
/-!
# `org.eclipse.elk.alg.radial.options.RadialMetaDataProvider`

Port of `radial_meta_data_provider.rs` (elk-rs). `apply` registers, in Rust order: the algorithm
entry `org.eclipse.elk.radial` ("ELK Radial", category `org.eclipse.elk.radial`, preview image
`images/radial_layout.png`), the twelve radial options (`CENTER_ON_ROOT`, `ORDER_ID`, `RADIUS`,
`ROTATE`, the three `rotation` group options, `COMPACTOR`, `COMPACTION_STEP_SIZE` with lower
bound `0`, `SORTER`, `WEDGE_CRITERIA`, `OPTIMIZATION_CRITERIA`) and the twenty option supports.
Like elk-rs, no legacy ids, no dependencies and no upper bounds are registered.

The four enum options (`COMPACTOR`, `SORTER`, `WEDGE_CRITERIA`, `OPTIMIZATION_CRITERIA`) are
registered with their enum choices and the enum parser, like the Java provider (whose
`LayoutOptionData` derives both from the enum class), so their string values from JSON / ELK Text
take effect. elk-rs registers them without choices and parser and ignores those strings
(`parse_value` returns `None`); elk-lean followed that before agent OPT ("oracle 특이점" F6).
`enumParserProvider` registers the same four entries again (kept for the tests that install it).
-/
namespace Elk.Alg.Radial.Options

open Elk Elk.Graph Elk.Core.Data Elk.Core.Options

namespace RadialMetaDataProvider

/-- `register_algorithm`. -/
def registerAlgorithm (r : Registry) : Registry :=
  r.registerAlgorithm
    { id := RadialOptions.ALGORITHM_ID
      name := "ELK Radial"
      description := "A radial layout provider which is based on the algorithm of Peter Eades published in \"Drawing free trees.\", published by International Institute for Advanced Study of Social Information Science, Fujitsu Limited in 1991. The radial layouter takes a tree and places the nodes in radial order around the root. The nodes of the same tree level are placed on the same radius."
      previewImagePath := some "images/radial_layout.png"
      categoryId := some "org.eclipse.elk.radial"
      definingBundleId := some "org.eclipse.elk.alg.radial" }

/-- `register_option` for a non-enum option (the default is the property's default). -/
private def registerPlain {α : Type} [PropCodec α] (r : Registry) (property : Property α)
    (type : LayoutOptionType) (name description : String) (targets : Array LayoutOptionTarget)
    (visibility : LayoutOptionVisibility) (group : String := "")
    (lowerBound : Option OptionBound := none) : Registry :=
  r.registerOption
    { id := property.id, type, defaultValue := property.default.map PropCodec.enc, name, description,
      targets := EnumSet.of targets, visibility, group, lowerBound }

/-- `register_option` for an ENUM option with the Java choices (constant names in ordinal order)
and the enum parser (Java `LayoutOptionData.parseValue` of an `ENUM` option). -/
private def registerEnum {α : Type} [ElkEnum α] (r : Registry) (property : Property α)
    (name description : String) : Registry :=
  r.registerOption
    { id := property.id, type := .enum, defaultValue := property.default.map PropCodec.enc,
      name, description, targets := EnumSet.of #[.parents], visibility := .visible,
      choices := LayoutOptionData.enumChoices α, parser := some (LayoutOptionData.enumParser α) }

/-- `register_options`. -/
def registerOptions (r : Registry) : Registry :=
  let parents := #[LayoutOptionTarget.parents]
  let r := registerPlain r RadialOptions.CENTER_ON_ROOT .boolean "Center On Root"
    "Centers the layout on the root of the tree i.e. so that the central node is also the center node of the final layout. This introduces additional whitespace."
    parents .visible
  let r := registerPlain r RadialOptions.ORDER_ID .int "Order ID"
    "The id can be used to define an order for nodes of one radius. This can be used to sort them in the layer accordingly." #[.nodes] .visible
  let r := registerPlain r RadialOptions.RADIUS .double "Radius"
    "The radius option can be used to set the initial radius for the radial layouter."
    parents .visible
  let r := registerPlain r RadialOptions.ROTATE .boolean "Rotate"
    "The rotate option determines whether a rotation of the layout should be performed." parents .visible
  let r := registerEnum r RadialOptions.COMPACTOR "Compaction"
    "With the compacter option it can be determined how compaction on the graph is done. It can be chosen between none, the radial compaction or the compaction of wedges separately."
  let r := registerPlain r RadialOptions.COMPACTION_STEP_SIZE .int "Compaction Step Size"
    "Determine the size of steps with which the compaction is done. Step size 1 correlates to a compaction of 1 pixel per Iteration." parents .visible
    (lowerBound := some (OptionBound.atLeastInt 0))
  let r := registerEnum r RadialOptions.SORTER "Sorter"
    "Sort the nodes per radius according to the sorting algorithm. The strategies are none, by the given order id, or sorting them by polar coordinates."
  let r := registerEnum r RadialOptions.WEDGE_CRITERIA "Annulus Wedge Criteria"
    "Determine how the wedge for the node placement is calculated. It can be chosen between wedge determination by the number of leaves or by the maximum sum of diagonals."
  let r := registerEnum r RadialOptions.OPTIMIZATION_CRITERIA "Translation Optimization"
    "Find the optimal translation of the nodes of the first radii according to this criteria. For example edge crossings can be minimized."
  let r := registerPlain r RadialOptions.ROTATION_TARGET_ANGLE .double "Target Angle"
    "The angle in radians that the layout should be rotated to after layout."
    parents .visible "rotation"
  let r := registerPlain r RadialOptions.ROTATION_COMPUTE_ADDITIONAL_WEDGE_SPACE .boolean
    "Additional Wedge Space"
    "If set to true, modifies the target angle by rotating further such that space is left for an edge to pass in between the nodes. This option should only be used in conjunction with top-down layout."
    parents .advanced "rotation"
  let r := registerPlain r RadialOptions.ROTATION_OUTGOING_EDGE_ANGLES .boolean "Outgoing Edge Angles"
    "Calculate the required angle of connected nodes to leave space for an incoming edge. This option should only be used in conjunction with top-down layout."
    parents .advanced "rotation"
  r

/-- `register_supports`. -/
def registerSupports (r : Registry) : Registry :=
  let algo := RadialOptions.ALGORITHM_ID
  let ids : Array String := #[
    CoreOptions.POSITION.id, CoreOptions.SPACING_NODE_NODE.id, CoreOptions.NODE_SIZE_CONSTRAINTS.id,
    CoreOptions.NODE_SIZE_MINIMUM.id, CoreOptions.NODE_SIZE_OPTIONS.id,
    CoreOptions.NODE_LABELS_PLACEMENT.id, CoreOptions.OMIT_NODE_MICRO_LAYOUT.id,
    CoreOptions.PORT_LABELS_PLACEMENT.id,
    RadialOptions.COMPACTION_STEP_SIZE.id, RadialOptions.COMPACTOR.id, RadialOptions.ROTATE.id,
    RadialOptions.ROTATION_TARGET_ANGLE.id, RadialOptions.ROTATION_COMPUTE_ADDITIONAL_WEDGE_SPACE.id,
    RadialOptions.ROTATION_OUTGOING_EDGE_ANGLES.id, RadialOptions.OPTIMIZATION_CRITERIA.id,
    RadialOptions.ORDER_ID.id, RadialOptions.RADIUS.id, RadialOptions.SORTER.id,
    RadialOptions.WEDGE_CRITERIA.id, RadialOptions.CENTER_ON_ROOT.id]
  ids.foldl (fun r id => r.addOptionSupport algo id none) r

/-- The four enum options with choices and parser, as `registerOptions` registers them (before
agent OPT the default registration had neither, like elk-rs). Registering it replaces the entries in
place. -/
def enumParserProvider : LayoutMetaDataProvider where
  apply r :=
    let withParser {α : Type} [ElkEnum α] (r : Registry) (property : Property α)
        (name description : String) : Registry :=
      r.registerOption
        { id := property.id, type := .enum, defaultValue := property.default.map PropCodec.enc,
          name, description, targets := EnumSet.of #[.parents], visibility := .visible,
          choices := LayoutOptionData.enumChoices α, parser := some (LayoutOptionData.enumParser α) }
    let r := withParser r RadialOptions.COMPACTOR "Compaction"
      "With the compacter option it can be determined how compaction on the graph is done. It can be chosen between none, the radial compaction or the compaction of wedges separately."
    let r := withParser r RadialOptions.SORTER "Sorter"
      "Sort the nodes per radius according to the sorting algorithm. The strategies are none, by the given order id, or sorting them by polar coordinates."
    let r := withParser r RadialOptions.WEDGE_CRITERIA "Annulus Wedge Criteria"
      "Determine how the wedge for the node placement is calculated. It can be chosen between wedge determination by the number of leaves or by the maximum sum of diagonals."
    withParser r RadialOptions.OPTIMIZATION_CRITERIA "Translation Optimization"
      "Find the optimal translation of the nodes of the first radii according to this criteria. For example edge crossings can be minimized."

/-- `RadialMetaDataProvider::apply`. -/
def metaDataProvider : LayoutMetaDataProvider where
  apply r := registerSupports (registerOptions (registerAlgorithm r))

/-- `LayoutMetaDataService::register_layout_meta_data_provider(&RadialMetaDataProvider)`.
Not run at module initialisation; `Elk.Alg.Radial.Init` installs it as an init hook. -/
def register : IO Unit := LayoutMetaDataService.registerLayoutMetaDataProvider metaDataProvider

end RadialMetaDataProvider

end Elk.Alg.Radial.Options
