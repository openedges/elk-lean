import Elk.Core.Options.CoreOptions
/-!
# `org.eclipse.elk.core.options.BoxLayouterOptions`

Option constants of the box layouter. The Java class is also an `ILayoutMetaDataProvider`, but only
for the algorithm entry (`Elk.Core.Init.boxAlgorithmData`): the option `box.packingMode` is
registered by `CoreOptions` (`Elk.Core.Options.CoreOptions.metaDataProvider`).
-/
namespace Elk.Core.Options

open Elk Elk.Graph Elk.Core.Math Elk.Core.Data

namespace BoxLayouterOptions

/-- `BoxLayouterOptions.ALGORITHM_ID`. -/
def ALGORITHM_ID : String := "org.eclipse.elk.box"

/-- `BoxLayouterOptions.PADDING`: `CoreOptions.PADDING` with the box default `new ElkPadding(15)`
(`Core.melk`: `supports padding = new ElkPadding(15)`; elk-rs reuses the core default 12). -/
def PADDING : Property ElkPadding := Property.ofProperty CoreOptions.PADDING (ElkPadding.ofAny 15.0)
/-- `BoxLayouterOptions.SPACING_NODE_NODE`: `CoreOptions.SPACING_NODE_NODE` with the box default
`15` (elk-rs: the core default 20). -/
def SPACING_NODE_NODE : Property Float := Property.ofProperty CoreOptions.SPACING_NODE_NODE 15.0
/-- `BoxLayouterOptions.PRIORITY`: `CoreOptions.PRIORITY` with the box default `0`. -/
def PRIORITY : Property Int := Property.ofProperty CoreOptions.PRIORITY 0
/-- `BoxLayouterOptions.EXPAND_NODES`. -/
def EXPAND_NODES : Property Bool := CoreOptions.EXPAND_NODES
/-- `BoxLayouterOptions.INTERACTIVE`. -/
def INTERACTIVE : Property Bool := CoreOptions.INTERACTIVE
/-- `BoxLayouterOptions.NODE_SIZE_CONSTRAINTS`. -/
def NODE_SIZE_CONSTRAINTS : Property (EnumSet SizeConstraint) := CoreOptions.NODE_SIZE_CONSTRAINTS
/-- `BoxLayouterOptions.NODE_SIZE_OPTIONS`. -/
def NODE_SIZE_OPTIONS : Property (EnumSet SizeOptions) := CoreOptions.NODE_SIZE_OPTIONS
/-- `BoxLayouterOptions.ASPECT_RATIO`: `CoreOptions.ASPECT_RATIO` with the box default `1.3f`, i.e.
the `float` literal widened to `double` (`1.2999999523162842`, checked against ELK Java 0.12.0;
elk-rs has no default and falls back to `DEF_ASPECT_RATIO = 1.3`). -/
def ASPECT_RATIO : Property Float := Property.ofProperty CoreOptions.ASPECT_RATIO (1.3 : Float32).toFloat
/-- `BoxLayouterOptions.NODE_SIZE_MINIMUM`. -/
def NODE_SIZE_MINIMUM : Property KVector := CoreOptions.NODE_SIZE_MINIMUM
/-- `BoxLayouterOptions.BOX_PACKING_MODE`. -/
def BOX_PACKING_MODE : Property PackingMode := CoreOptions.BOX_PACKING_MODE

end BoxLayouterOptions

end Elk.Core.Options
