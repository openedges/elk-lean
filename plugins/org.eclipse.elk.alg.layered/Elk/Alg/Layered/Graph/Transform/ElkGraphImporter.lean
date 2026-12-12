import Std.Data.HashMap
import Std.Data.HashSet
import Elk.Core.Util.ElkUtil
import Elk.Core.Util.Adapters.ElkGraphAdapters
import Elk.Alg.Common.NodeSpacing.Calculators.NodeLabelAndSizeCalculator
import Elk.Alg.Layered.Graph.LGraphUtil
import Elk.Alg.Layered.Options.LayeredSpacings
import Elk.Alg.Layered.Graph.Transform.IGraphTransformer
import Elk.Alg.Layered.Graph.Transform.ElkGraphLayoutTransferrer
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.layered.graph.transform.ElkGraphImporter`

Port of elk-rs `graph/transform/elk_graph_importer.rs` (Java `ElkGraphImporter`): "Implements the
graph import aspect of `ElkGraphTransformer`." It turns an ElkGraph (`ElkM` state) into layered
graphs in the arena (`LayeredM` state), both inside `LImportM`.

State (Rust struct fields, kept in an `IO.Ref` so that `importGraph`/`applyLayout` take the
importer by value): `nodeMap : ElkNode → LNode`, `portMap : ElkPort → LPort` (external ports map
to the port of their dummy node), `labelMap`, the top-level ElkGraph/`LGraph`, and the shared
`OriginStore` (`ledges : ElkEdge → LEdge`). The Rust origin ids are the ElkGraph ids carried by
`Origin.elkNode/elkPort/elkEdge/elkLabel` (also on every `LGraph`: `LGraphInternals.origin`).

Internal properties are typed fields (`PORTING.md` §15): `ORIGIN` → `internal.origin`,
`COMPOUND_NODE`, `INSIDE_CONNECTIONS`, `GRAPH_PROPERTIES`, `MAX_MODEL_ORDER_NODES`,
`CB_NUM_MODEL_ORDER_GROUPS`, `COORDINATE_SYSTEM_ORIGIN`. `MODEL_ORDER` is stored on the ElkGraph
elements under its Java id `modelOrder` (`ELK_MODEL_ORDER`, as Rust/Java do) and moved into
`internal.modelOrder` when a node, port or edge is created; the key is removed from the copied
option map so that the typed field is the only copy.

elk-rs behaviour reproduced where it differs from Java (Rust is the oracle):
* `createLGraph` neither defaults `DIRECTION` nor installs a `LABEL_MANAGER`; the padding is
  `PADDING` + `computeInsideNodeLabelPadding(node, RIGHT)`. `RANDOM` is left to `GraphConfigurator`.
* Hierarchical import follows Java (agent HMO for the nodes, GS for the rest): the nodes in one
  breadth-first queue over the hierarchy (`importHierarchicalGraph`, also for `INHERIT` hierarchy
  handling; elk-rs recursed depth first, a child's nested graph imported right after its node), one
  breadth-first index over the hierarchy for node model orders
  (`assignHierarchicalNodeModelOrders`, `NO_LAYOUT` nodes included) and one for edges
  (`assignHierarchicalEdgeModelOrders`); `MAX_MODEL_ORDER_NODES` and `CB_NUM_MODEL_ORDER_GROUPS` only
  on the top-level graph (nested graphs: `maxModelOrderNodesNull`); the edges once all nodes exist, in
  Java's breadth-first graph order (`importHierarchicalEdges`, which also visits the edges inside a
  `NO_LAYOUT` compound node without `ALGORITHM` and fails on them with Java's "could not be found"
  `UnsupportedGraphException`). elk-rs imported a level's edges right after its nodes (nested levels
  first) with per-level model orders. The flat import follows Java as well
  (`importFlatGraphEdgesJava`: only edges between children or between a child and the graph,
  hierarchy-crossing edges are left to no run without an error).
* `COMPOUND_NODE` on a node requires children or an actual inside self loop edge.
* `transformPort` marks `INSIDE_CONNECTIONS` via `ElkGraphAdapters.hasCompoundConnections`;
  `transformEdge` additionally marks the ports of descendant-connecting and inside self-loop edges.
* `transformEdge` checks Java's `checkEdgeValidity`, takes the first source/target, copies all options
  except `JUNCTION_POINTS` (Java sets them to `null`: they are recomputed) and sets `NO_LAYOUT = false`
  (Java keeps the copied value; no reader of an `LEdge`'s `NO_LAYOUT` exists, and only edges with
  `NO_LAYOUT = false` are transformed).

ELK Java followed where elk-rs differs (ELK Java is the result reference):
* the flat import's edge selection (`importFlatGraphEdgesJava`) and the exception texts of
  `transformEdge` / `checkEdgeValidity` / `ElkGraphUtil.getSourceNode` (EMF `toString` of the edge);
* `calculateMinimumGraphSize`: the parent's `DIRECTION`, no fixed-port-label shortcut, and the
  aliasing of the ElkNode's own `NODE_SIZE_CONSTRAINTS` / `NODE_SIZE_MINIMUM` values;
* `SPACING_BASE_VALUE` (`applySpacingBaseValue`, top-level graph and nested graphs of a
  hierarchical import; elk-rs ignored it before `b5e73b33`);
* `checkExternalPorts` without elk-rs's rule that edgeless ports of a root graph with side-fixed
  `PORT_CONSTRAINTS` are external ports (removed in elk-rs `945083aa`): such a graph is imported
  without external port dummies;
* an edge end at a port that was not transformed (`NO_LAYOUT`) gets a new port of the port's node
  like an edge end at a node (`resolvePort`; elk-rs `ea7bf845`).

Not ported: the `ElkTrace` diagnostics (`compound_width`, `import_port_order`,
`import_edge_selection`, `inside_yo`, `edge_origin_map`), which only print to stderr.
-/

namespace Elk.Alg.Layered.Graph.Transform

open Elk.Graph Elk.Core Elk.Core.Math Elk.Core.Options Elk.Core.Util Elk.Core.Util.Adapters
open Elk.Alg.Common.NodeSpacing Elk.Alg.Layered.Graph Elk.Alg.Layered.Options Elk.Alg.Layered.Components
open LayeredM

/-- The mutable part of the importer (Rust `ElkGraphImporter` fields). -/
structure ElkGraphImporterState where
  /-- Rust `node_map` (Java `nodeAndPortMap` for nodes). -/
  nodeMap : Std.HashMap NodeId LNodeId := {}
  /-- Rust `port_map` (external ports: the dummy's port). -/
  portMap : Std.HashMap PortId LPortId := {}
  /-- Rust `label_map`. -/
  labelMap : Std.HashMap LabelId LLabelId := {}
  /-- Rust `top_level_elkgraph`. -/
  topLevelElkGraph : Option NodeId := none
  /-- Rust `top_level_lgraph`. -/
  topLevelLGraph : Option LGraphId := none
  /-- The last `needsModelOrderBasedOnParent` result (parent node, value): the node loops ask it for
  every child of the same parent. Cleared when a node loop starts; within a loop the importer writes
  none of the options it reads (only `modelOrder`, port constraints and size options). -/
  parentModelOrder : Option (NodeId × Bool) := none

/-- `ElkGraphImporter`: the importer state plus the (possibly shared) `OriginStore`. -/
structure ElkGraphImporter where
  state : IO.Ref ElkGraphImporterState
  /-- Rust `OriginStore::register_ledge` registry. -/
  ledges : IO.Ref OriginStore

namespace ElkGraphImporter

/-- `InternalProperties.MODEL_ORDER` (`modelOrder`) as stored on ElkGraph elements. -/
def ELK_MODEL_ORDER : Property Int := Property.mk' "modelOrder"

/-- `new ElkGraphImporter()` with a fresh origin store. -/
def new : IO ElkGraphImporter := do
  return { state := ← IO.mkRef {}, ledges := ← IO.mkRef {} }

/-- Rust `ElkGraphImporter::new(origin_store)`: an importer registering edges in `store`. -/
def withOriginStore (store : IO.Ref OriginStore) : IO ElkGraphImporter := do
  return { state := ← IO.mkRef {}, ledges := store }

/-! ## Small helpers -/

@[inline] private def elkNode (n : NodeId) : LImportM ElkNode := liftElk (ElkM.getNode n)
@[inline] private def elkPort (p : PortId) : LImportM ElkPort := liftElk (ElkM.getPort p)
@[inline] private def elkEdge (e : EdgeId) : LImportM ElkEdge := liftElk (ElkM.getEdge e)
@[inline] private def elkLabel (l : LabelId) : LImportM ElkLabel := liftElk (ElkM.getLabel l)
@[inline] private def withElk {α : Type} (f : ElkGraph → α) : LImportM α := liftElk (ElkM.withGraph f)

/-- The node of the first shape of an edge end list (`connectable_shape_to_node(shapes[0])`). -/
private def firstNode (g : ElkGraph) (shapes : Array ConnectableId) : Option NodeId :=
  shapes[0]?.bind (ElkGraphUtil.connectableShapeToNode g)

/-- EMF `ElkNodeImpl.toString()` / `ElkPortImpl.toString()`: `<kind>`, then ` "<identifier>"` (else
` "<first label text>"` when non-empty), then ` (x,y | width,height)` (Java `Double.toString`). -/
private def shapeJavaString (g : ElkGraph) (kind : String) (identifier : Option String) (labels : Array LabelId)
    (x y w h : Float) : String :=
  let name := match identifier with
    | some id => if id.isEmpty then none else some id
    | none => none
  let name := match name with
    | some n => some n
    | none => labels[0]?.bind fun l => let t := (g.label l).text; if t.isEmpty then none else some t
  let nameStr := match name with
    | some n => s!" \"{n}\""
    | none => ""
  s!"{kind}{nameStr} ({Float.toJavaString x},{Float.toJavaString y} | {Float.toJavaString w},{Float.toJavaString h})"

/-- `toString()` of an edge end (`ElkConnectableShape`). -/
private def connectableJavaString (g : ElkGraph) : ConnectableId → String
  | .node n => let nd := g.node n; shapeJavaString g "ElkNode" nd.identifier nd.labels nd.x nd.y nd.width nd.height
  | .port p => let pt := g.port p; shapeJavaString g "ElkPort" pt.identifier pt.labels pt.x pt.y pt.width pt.height

/-- EMF `ElkEdgeImpl.toString()`: `ElkEdge`, ` "<identifier>"` (else the first non-empty label
text), then the sources and targets joined by `, ` around ` -> ` (a hyperedge brackets both lists). -/
def elkEdgeJavaString (g : ElkGraph) (e : EdgeId) : String :=
  let edge := g.edge e
  let name := match edge.identifier with
    | some id => if id.isEmpty then none else some id
    | none => none
  let name := match name with
    | some n => some n
    | none => edge.labels[0]?.bind fun l => let t := (g.label l).text; if t.isEmpty then none else some t
  let nameStr := match name with
    | some n => s!" \"{n}\""
    | none => ""
  let hyperedge := !(edge.sources.size <= 1 && edge.targets.size <= 1)
  let srcs := ", ".intercalate (edge.sources.toList.map (connectableJavaString g))
  let tgts := ", ".intercalate (edge.targets.toList.map (connectableJavaString g))
  if hyperedge then s!"ElkEdge{nameStr} [{srcs}] -> [{tgts}]"
  else s!"ElkEdge{nameStr} {srcs} -> {tgts}"

/-- Java's `UnsupportedGraphException` of `transformEdge` when the source or the target of an edge
was not transformed (a `NO_LAYOUT` end node, or an end in a part of the hierarchy that another
layout run handles). -/
def throwEdgeEndNotFound {α : Type} (elkedge : EdgeId) : LImportM α := do
  let text ← withElk (elkEdgeJavaString · elkedge)
  throwUnsupportedGraph s!"The source or the target of edge {text} could not be found. This usually happens when an edge connects a node laid out by ELK Layered to a node in another level of hierarchy laid out by either another instance of ELK Layered or another layout algorithm alltogether. The former can be solved by setting the hierarchyHandling option to INCLUDE_CHILDREN."

/-- Java `checkEdgeValidity(edge)`: one source and one target (`UnsupportedGraphException`). -/
def checkEdgeValidity (elkedge : EdgeId) : LImportM Unit := do
  let edge ← elkEdge elkedge
  if edge.sources.isEmpty then throwUnsupportedGraph "Edges must have a source."
  else if edge.targets.isEmpty then throwUnsupportedGraph "Edges must have a target."
  else if !(edge.sources.size <= 1 && edge.targets.size <= 1) then throwUnsupportedGraph "Hyperedges are not supported."

/-- The `GRAPH_PROPERTIES` of an `LGraph`. -/
@[inline] private def graphProperties (lgraph : LGraphId) : LImportM (EnumSet GraphProperties) := do
  return (← getGraph lgraph).internal.graphProperties

/-- Sets the `GRAPH_PROPERTIES` of an `LGraph`. -/
@[inline] private def setGraphProperties (lgraph : LGraphId) (gp : EnumSet GraphProperties) : LImportM Unit :=
  modifyGraph lgraph fun g => { g with internal := { g.internal with graphProperties := gp } }

/-- Rust `node_for(node)`. -/
@[inline] private def nodeFor (imp : ElkGraphImporter) (n : NodeId) : LImportM (Option LNodeId) := do
  return (← imp.state.get).nodeMap.get? n

/-- Copy of an ElkGraph option map for a layered element (`copy_properties` into an empty map)
without the `modelOrder` key, which becomes the typed `internal.modelOrder`. -/
private def copyOptions (props : PropertyMap) : PropertyMap × Option Int :=
  ((({} : PropertyMap).copyFrom props).remove ELK_MODEL_ORDER, props.get? ELK_MODEL_ORDER)

/-! ## Model order -/

/-- Rust `needs_model_order_based_on_parent(elkgraph)`: model-order based cycle breaking,
layering or node promotion, or any model-order crossing minimization option. -/
def needsModelOrderBasedOnParent (props : PropertyMap) : Bool :=
  let cycleBreaking := props.get! LayeredOptions.CYCLE_BREAKING_STRATEGY
  let modelOrderCycleBreaking := match cycleBreaking with
    | .modelOrder | .bfsNodeOrder | .dfsNodeOrder | .greedyModelOrder | .sccConnectivity | .sccNodeType => true
    | _ => false
  let layering := props.get! LayeredOptions.LAYERING_STRATEGY
  let nodePromotion := props.get! LayeredOptions.LAYERING_NODE_PROMOTION_STRATEGY
  let modelOrderLayering := (match layering with
    | .bfModelOrder | .dfModelOrder => true
    | _ => false) || (match nodePromotion with
    | .modelOrderLeftToRight | .modelOrderRightToLeft => true
    | _ => false)
  let orderingStrategy := props.getD LayeredOptions.CONSIDER_MODEL_ORDER_STRATEGY OrderingStrategy.none
  let forceNodeModelOrder := props.getD LayeredOptions.CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER false
  let componentOrdering := props.getD LayeredOptions.CONSIDER_MODEL_ORDER_COMPONENTS ComponentOrderingStrategy.none
  let nodeInfluence := props.getD LayeredOptions.CONSIDER_MODEL_ORDER_CROSSING_COUNTER_NODE_INFLUENCE 0.0
  let portInfluence := props.getD LayeredOptions.CONSIDER_MODEL_ORDER_CROSSING_COUNTER_PORT_INFLUENCE 0.0
  let modelOrderCrossingMinimization := orderingStrategy != .none || forceNodeModelOrder ||
    componentOrdering != .none || nodeInfluence != 0.0 || portInfluence != 0.0
  modelOrderCycleBreaking || modelOrderLayering || modelOrderCrossingMinimization

/-- Rust `needs_model_order(child)`: the parent asks for model order and the child does not opt
out (`CONSIDER_MODEL_ORDER_NO_MODEL_ORDER`). -/
private def needsModelOrder (imp : ElkGraphImporter) (child : NodeId) : LImportM Bool := do
  let nd ← elkNode child
  match nd.parent with
  | none => return false
  | some parent =>
    let parentNeeds ← match (← imp.state.get).parentModelOrder with
      | some (p, v) => if p == parent then pure v else computeParent parent
      | none => computeParent parent
    return parentNeeds && !nd.props.getD LayeredOptions.CONSIDER_MODEL_ORDER_NO_MODEL_ORDER false
where
  /-- `needsModelOrderBasedOnParent` of `parent`, remembered for the next child. -/
  computeParent (parent : NodeId) : LImportM Bool := do
    let v := needsModelOrderBasedOnParent (← elkNode parent).props
    imp.state.modify fun s => { s with parentModelOrder := some (parent, v) }
    return v

/-- Forgets the remembered `needsModelOrderBasedOnParent` result (start of a node loop). -/
private def clearParentModelOrder (imp : ElkGraphImporter) : LImportM Unit :=
  imp.state.modify fun s => { s with parentModelOrder := none }

/-- Converts an elk-rs `org.eclipse.elk.alg.layered.*` option id to ELK Java's
`org.eclipse.elk.layered.*` id for exception messages (`ensureNoModelOrderStrategies`). -/
private def javaOptionId {α : Type} (p : Property α) : String :=
  let pfx := "org.eclipse.elk.alg.layered."
  if p.id.startsWith pfx then "org.eclipse.elk.layered." ++ (p.id.drop pfx.length).toString
  else p.id

/-- Java `ElkGraphTransformer.getIdentifier(ElkNode)`: identifier prefixed by non-empty ancestor
identifiers (`parent.child`), else `none`. -/
private def elkNodeIdentifier (g : ElkGraph) (node : NodeId) : Option String := Id.run do
  let some id := (g.node node).identifier | return none
  if id.isEmpty then return none
  let mut path := id
  let mut current := (g.node node).parent
  for _ in [0:g.nodes.size] do
    let some parent := current | break
    let some parentId := (g.node parent).identifier | break
    if parentId.isEmpty then break
    path := parentId ++ "." ++ path
    current := (g.node parent).parent
  return some path

/-- Java `ElkGraphTransformer.getOriginIdentifier(LNode)` for an `LNode` origin. -/
private def originNodeIdentifier (g : ElkGraph) : Origin → Option String
  | .elkNode n => elkNodeIdentifier g n
  | _ => none

/-- Java `ElkGraphImporter.ensureNoModelOrderStrategies(lnode, nestedGraph)` (ELK 0.12.2 `#1241`):
ensures that a nested graph laid out as part of its parent's hierarchy (`INCLUDE_CHILDREN`) does
not configure a model order strategy that reads `MAX_MODEL_ORDER_NODES` or
`CB_NUM_MODEL_ORDER_GROUPS`. Throws `UnsupportedConfigurationException` otherwise. Uses ELK
Java's `org.eclipse.elk.layered.*` option ids in the message to match ELK Java exactly. -/
def ensureNoModelOrderStrategies (lnode : LNodeId) (nestedGraph : LGraphId) : LImportM Unit := do
  let props := (← getGraph nestedGraph).props
  let cycleBreaking := props.getD LayeredOptions.CYCLE_BREAKING_STRATEGY CycleBreakingStrategy.greedy
  let mut setting : Option String := none
  match cycleBreaking with
  | .modelOrder | .greedyModelOrder | .sccConnectivity | .sccNodeType =>
    setting := some s!"{javaOptionId LayeredOptions.CYCLE_BREAKING_STRATEGY} {cycleBreaking}"
  | .dfsNodeOrder | .bfsNodeOrder =>
    if props.getD LayeredOptions.GROUP_MODEL_ORDER_CB_GROUP_ORDER_STRATEGY GroupOrderStrategy.onlyWithinGroup == .enforced then
      setting := some s!"{javaOptionId LayeredOptions.CYCLE_BREAKING_STRATEGY} {cycleBreaking} with {javaOptionId LayeredOptions.GROUP_MODEL_ORDER_CB_GROUP_ORDER_STRATEGY} {GroupOrderStrategy.enforced}"
  | _ => pure ()
  let orderingStrategy := props.getD LayeredOptions.CONSIDER_MODEL_ORDER_STRATEGY OrderingStrategy.none
  if setting.isNone && orderingStrategy != .none then
    setting := some s!"{javaOptionId LayeredOptions.CONSIDER_MODEL_ORDER_STRATEGY} {orderingStrategy}"
  -- Only the barycenter heuristic of the layer sweep crossing minimizer reads the model order
  if setting.isNone && props.getD LayeredOptions.CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER false
      && props.getD LayeredOptions.CROSSING_MINIMIZATION_STRATEGY CrossingMinimizationStrategy.layerSweep == .layerSweep then
    setting := some s!"{javaOptionId LayeredOptions.CROSSING_MINIMIZATION_FORCE_NODE_MODEL_ORDER} true"
  if let some found := setting then
    let elkGraph ← withElk id
    let designation := (← get).nodeDesignationWith (originNodeIdentifier elkGraph) lnode
    throwUnsupportedConfiguration
      s!"Node '{designation}' sets {found}, but it is laid out as part of its parent's hierarchy (hierarchy handling {HierarchyHandling.includeChildren}), which does not support model order strategies in nested graphs. Remove the option or lay this subgraph out with hierarchy handling {HierarchyHandling.separateChildren}."

/-- Rust `set_element_model_order_for_node`. -/
private def setElementModelOrderForNode (n : NodeId) (modelOrder : Int) : LImportM Unit :=
  liftElk (ElkM.setNodeProp n ELK_MODEL_ORDER modelOrder)

/-- Rust `set_element_model_order_for_edge`. -/
private def setElementModelOrderForEdge (e : EdgeId) (modelOrder : Int) : LImportM Unit :=
  liftElk (ElkM.modifyEdge e fun x => { x with props := x.props.set ELK_MODEL_ORDER modelOrder })

/-- Rust `set_element_model_order_for_port`. -/
private def setElementModelOrderForPort (p : PortId) (modelOrder : Int) : LImportM Unit :=
  liftElk (ElkM.modifyPort p fun x => { x with props := x.props.set ELK_MODEL_ORDER modelOrder })

/-! ## Pure ElkGraph queries -/

/-- Rust `has_inside_self_loop_edge(node)` (Java `hasInsideSelfLoops`): inside self loops are
activated on the node and one of its outgoing edges is a self loop with `INSIDE_SELF_LOOPS_YO`. -/
def hasInsideSelfLoopEdge (g : ElkGraph) (node : NodeId) : Bool := Id.run do
  if !(g.node node).props.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false then return false
  for e in ElkGraphUtil.allOutgoingEdges g node do
    if !ElkGraphUtil.isSelfloop g e then continue
    if (g.edge e).props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false then return true
  return false

/-- Rust `calculate_external_port_net_flow(elkport)` (Java `calculateNetFlow`): outgoing minus
incoming votes (edges into the graph's children count as input, inside self loops reversed).
`none` for a port without parent node (Rust `expect` panics). -/
def calculateExternalPortNetFlow (g : ElkGraph) (elkport : PortId) : Option Int := Id.run do
  let pt := g.port elkport
  let some elkgraph := pt.parent | return none
  let insideSelfLoopsEnabled := (g.node elkgraph).props.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false
  let mut outputPortVote : Int := 0
  let mut inputPortVote : Int := 0
  for e in pt.outgoingEdges do
    let edge := g.edge e
    let isSelfLoop := ElkGraphUtil.isSelfloop g e
    let insideLoop := edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
    let isInsideSelfLoop := isSelfLoop && insideSelfLoopsEnabled && insideLoop
    if isSelfLoop && isInsideSelfLoop then inputPortVote := inputPortVote + 1
    else if isSelfLoop && !isInsideSelfLoop then outputPortVote := outputPortVote + 1
    else
      match firstNode g edge.targets with
      | some targetNode =>
        if (g.node targetNode).parent == some elkgraph || targetNode == elkgraph then
          inputPortVote := inputPortVote + 1
        else outputPortVote := outputPortVote + 1
      | none => outputPortVote := outputPortVote + 1
  for e in pt.incomingEdges do
    let edge := g.edge e
    let isSelfLoop := ElkGraphUtil.isSelfloop g e
    let insideLoop := edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
    let isInsideSelfLoop := isSelfLoop && insideSelfLoopsEnabled && insideLoop
    if isSelfLoop && isInsideSelfLoop then outputPortVote := outputPortVote + 1
    else if isSelfLoop && !isInsideSelfLoop then inputPortVote := inputPortVote + 1
    else
      match firstNode g edge.sources with
      | some sourceNode =>
        if (g.node sourceNode).parent == some elkgraph || sourceNode == elkgraph then
          outputPortVote := outputPortVote + 1
        else inputPortVote := inputPortVote + 1
      | none => inputPortVote := inputPortVote + 1
  return some (outputPortVote - inputPortVote)

/-- Rust `is_connected_to_external_nodes(elkport)`: an edge of the port leads to a node that is
not a descendant of the port's node. `none` for a port without parent node. -/
def isConnectedToExternalNodes (g : ElkGraph) (elkport : PortId) : Option Bool := Id.run do
  let pt := g.port elkport
  let some parent := pt.parent | return none
  for e in pt.outgoingEdges do
    if let some targetNode := firstNode g (g.edge e).targets then
      if !ElkGraphUtil.isDescendant g targetNode parent then return some true
  for e in pt.incomingEdges do
    if let some sourceNode := firstNode g (g.edge e).sources then
      if !ElkGraphUtil.isDescendant g sourceNode parent then return some true
  return some false

/-- The number of edges of `port` that make it an external port of `elkgraph` (inside self loops
and edges to children), counting stops at 2 (Rust `check_external_ports` inner loop). -/
private def externalPortEdgeCount (g : ElkGraph) (elkgraph : NodeId) (enableSelfLoops : Bool) (port : PortId) : Nat := Id.run do
  let mut externalPortEdges := 0
  for e in ElkGraphUtil.allIncidentEdgesForShape g (.port port) do
    let edge := g.edge e
    let portIsSource := edge.sources.any (· == .port port)
    let portIsTarget := edge.targets.any (· == .port port)
    let isSelfLoop := ElkGraphUtil.isSelfloop g e
    let insideLoop := edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
    let isInsideSelfLoop := enableSelfLoops && isSelfLoop && insideLoop
    let connectsToChild :=
      if portIsSource then
        ((firstNode g edge.targets).bind fun n => (g.node n).parent) == some elkgraph
      else if portIsTarget then
        ((firstNode g edge.sources).bind fun n => (g.node n).parent) == some elkgraph
      else false
    if isInsideSelfLoop || connectsToChild then
      externalPortEdges := externalPortEdges + 1
      if externalPortEdges > 1 then break
  return externalPortEdges

/-- Java `checkExternalPorts(elkgraph, graphProperties)`: `EXTERNAL_PORTS` if a port has an edge to
a child or an inside self loop (or, with inside port labels, a label), `HYPEREDGES` if a port has
more than one such edge. Edgeless ports of a root graph are no external ports, whatever its port
constraints (elk-rs counted them for side-fixed constraints until `945083aa`). -/
def checkExternalPorts (g : ElkGraph) (elkgraph : NodeId) (graphProperties : EnumSet GraphProperties) :
    EnumSet GraphProperties := Id.run do
  let nd := g.node elkgraph
  let enableSelfLoops := nd.props.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false
  let portLabelPlacement := nd.props.getD CoreOptions.PORT_LABELS_PLACEMENT PortLabelPlacement.outsideSet
  let mut hasExternalPorts := false
  let mut hasHyperedges := false
  for port in nd.ports do
    if hasExternalPorts && hasHyperedges then break
    let externalPortEdges := externalPortEdgeCount g elkgraph enableSelfLoops port
    if externalPortEdges > 0 then hasExternalPorts := true
    else if portLabelPlacement.contains .inside && !(g.port port).labels.isEmpty then
      hasExternalPorts := true
    if externalPortEdges > 1 then hasHyperedges := true
  let mut result := graphProperties
  if hasExternalPorts then result := result.insert .externalPorts
  if hasHyperedges then result := result.insert .hyperedges
  return result

/-- Rust `find_coordinate_system_origin(elkedge, top_level_elkgraph, top_level_lgraph)`: the
`LGraph` the edge coordinates must be made relative to on export, `none` when the edge's
containment in ELK Layered matches the ElkGraph containment. -/
private def findCoordinateSystemOrigin (imp : ElkGraphImporter) (elkedge : EdgeId) (topLevelElkGraph : NodeId)
    (topLevelLGraph : LGraphId) : LImportM (Option LGraphId) := do
  let edge ← elkEdge elkedge
  let some source ← withElk (firstNode · edge.sources) | return none
  let some target ← withElk (firstNode · edge.targets) | return none
  let sourceParent := (← elkNode source).parent
  let targetParent := (← elkNode target).parent
  match sourceParent, targetParent with
  | some sp, some tp => if sp == tp then return none
  | none, none => return none
  | _, _ => pure ()
  if ← withElk (ElkGraphUtil.isDescendant · target source) then return none
  let some origin := edge.containingNode | return none
  if origin == topLevelElkGraph then return some topLevelLGraph
  let some lnode ← nodeFor imp origin | return none
  return (← getNode lnode).nestedGraph

/-! ## Graph creation -/

/-- Rust `create_lgraph(elkgraph)` (Java `createLGraph`): a new `LGraph` with the ElkNode's options,
padding `PADDING + computeInsideNodeLabelPadding(node, RIGHT)`, `ORIGIN` and empty
`GRAPH_PROPERTIES`. -/
def createLGraph (elkgraph : NodeId) : LImportM LGraphId := do
  let adapters ← ElkGraphAdapters.adaptSingleNode elkgraph
  let nodeLabelPadding ← liftElk (NodeLabelAndSizeCalculator.computeInsideNodeLabelPadding adapters elkgraph .right)
  let props := (← elkNode elkgraph).props
  let padding := props.getD CoreOptions.PADDING {}
  LayeredM.createGraph {
    props := ({} : PropertyMap).copyFrom props
    padding := { top := padding.top + nodeLabelPadding.top, right := padding.right + nodeLabelPadding.right,
                 bottom := padding.bottom + nodeLabelPadding.bottom, left := padding.left + nodeLabelPadding.left }
    internal := { origin := some (.elkNode elkgraph), graphProperties := EnumSet.noneOf } }

/-- The spacing step of Java `importGraph` and `importHierarchicalGraph`: when the `LGraph` has
`SPACING_BASE_VALUE` (`hasProperty`: its own copy of the ElkNode's options, nothing inherited from
an ancestor), `LayeredSpacings.withBaseValue(value).apply(lgraph)` sets every layered spacing option
the graph does not set to `factor * value`. The values go to the `LGraph` only, not to the ElkNode
(Java's comment: a second layout of the same input must not see them). -/
def applySpacingBaseValue (lgraph : LGraphId) : LImportM Unit := do
  let some baseValue := (← getGraph lgraph).props.get? LayeredOptions.SPACING_BASE_VALUE | return
  let configurator := (LayeredSpacings.withBaseValue baseValue).build
  if configurator.noOp then return
  modifyGraph lgraph fun g => { g with props := configurator.applyToProperties g.props }

/-- Rust `should_calculate_minimum_graph_size(elkgraph)`: the node has size constraints. -/
private def shouldCalculateMinimumGraphSize (elkgraph : NodeId) : LImportM Bool := do
  return !((← elkNode elkgraph).props.getD LayeredOptions.NODE_SIZE_CONSTRAINTS EnumSet.noneOf).isEmpty

/-- Java `calculateMinimumGraphSize(elkgraph, lgraph)` (Rust `calculate_minimum_graph_size`): for a
non-root graph with size constraints, `UNDEFINED` port constraints of the ElkNode become `FREE` and
`NodeLabelAndSizeCalculator.process(adapt(parent), adaptSingleNode(elkgraph), false, true)` computes
(without applying anything, ignoring inside port labels) the minimum size; it is merged into
`NODE_SIZE_MINIMUM` (`Math.max`) and `MINIMUM_SIZE` is added to the size constraints.

Java details reproduced (ELK Java is the result reference; elk-rs differs in all three):
* the label cells are laid out for the parent graph's `DIRECTION` when the parent ElkNode has one
  (`process` reads `graph.getProperty(DIRECTION)` only if `graph.hasProperty(DIRECTION)`), else
  horizontally — not for the node's own direction;
* there is no early return for fixed port label placements;
* `lgraph.copyProperties(elkgraph)` shares the value objects, so the `EnumSet` that gets
  `MINIMUM_SIZE` and the `KVector` that gets the minimum are the ElkNode's own when it sets
  `NODE_SIZE_CONSTRAINTS` / `NODE_SIZE_MINIMUM` explicitly: both are written back to the ElkNode,
  and every `LNode` later imported from it (the compound node in the parent graph, or the node in
  the parent's own layout run after a separate child layout) sees them. Without an explicit
  `NODE_SIZE_MINIMUM` Java stores a fresh default copy on the `LGraph` only. -/
def calculateMinimumGraphSize (elkgraph : NodeId) (lgraph : LGraphId) : LImportM Unit := do
  let some parent := (← elkNode elkgraph).parent | return
  let mut sizeConstraints := (← getGraph lgraph).props.getD LayeredOptions.NODE_SIZE_CONSTRAINTS EnumSet.noneOf
  if sizeConstraints.isEmpty then return
  if (← elkNode elkgraph).props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined == .undefined then
    liftElk (ElkM.setNodeProp elkgraph LayeredOptions.PORT_CONSTRAINTS PortConstraints.free)
  let mut minSize := (← getGraph lgraph).props.getD LayeredOptions.NODE_SIZE_MINIMUM KVector.zero
  -- Java: NodeLabelAndSizeCalculator.process(adapt(parent), adaptSingleNode(elkgraph), false, true),
  -- i.e. compute-only and ignoring inside port labels; the label cells follow the parent's DIRECTION
  let parentProps := (← elkNode parent).props
  let layoutDirection := if parentProps.has CoreOptions.DIRECTION then
      parentProps.getD CoreOptions.DIRECTION Direction.undefined
    else Direction.undefined
  let adapters ← ElkGraphAdapters.adaptSingleNode elkgraph
  let calculatedMin ← liftElk (NodeLabelAndSizeCalculator.processWithOptions adapters elkgraph layoutDirection false true)
  minSize := ⟨javaMax calculatedMin.x minSize.x, javaMax calculatedMin.y minSize.y⟩
  sizeConstraints := sizeConstraints.insert .minimumSize
  let finalConstraints := sizeConstraints
  let finalMinSize := minSize
  modifyGraph lgraph fun g => { g with
    props := (g.props.set LayeredOptions.NODE_SIZE_CONSTRAINTS finalConstraints).set LayeredOptions.NODE_SIZE_MINIMUM finalMinSize }
  -- Java's aliasing: the ElkNode's own EnumSet / KVector were mutated
  let nodeProps := (← elkNode elkgraph).props
  if nodeProps.has LayeredOptions.NODE_SIZE_CONSTRAINTS then
    liftElk (ElkM.setNodeProp elkgraph LayeredOptions.NODE_SIZE_CONSTRAINTS finalConstraints)
  if nodeProps.has LayeredOptions.NODE_SIZE_MINIMUM then
    liftElk (ElkM.setNodeProp elkgraph LayeredOptions.NODE_SIZE_MINIMUM finalMinSize)

/-! ## External port sides -/

/-- Rust `ensure_defined_port_side(lgraph, elkport)` (Java `ensureDefinedPortSide`): without
side-fixed port constraints the side follows the net flow (positive: the layout direction's side,
else the opposite); otherwise an undefined side is computed from the position (falling back to the
layout direction's side). The side is stored as the ElkPort's `PORT_SIDE`. -/
def ensureDefinedPortSide (lgraph : LGraphId) (elkport : PortId) : LImportM Unit := do
  let direction ← LGraphUtil.getDirection lgraph
  let portConstraints := (← getGraph lgraph).props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined
  let mut portSide := (← elkPort elkport).props.getD LayeredOptions.PORT_SIDE PortSide.undefined
  if !portConstraints.isSideFixed then
    let some netFlow ← withElk (calculateExternalPortNetFlow · elkport)
      | throwIllegalState "port must have a parent node"
    portSide := if netFlow > 0 then PortSide.fromDirection direction else (PortSide.fromDirection direction).opposed
  else if portSide == .undefined then
    let calculated ← withElk (ElkUtil.calcPortSide · elkport direction)
    portSide := if calculated != .undefined then calculated else PortSide.fromDirection direction
  let side := portSide
  liftElk (ElkM.modifyPort elkport fun p => { p with props := p.props.set LayeredOptions.PORT_SIDE side })

/-! ## Labels, ports, nodes -/

/-- Rust `transform_label(elklabel)` (Java `transformLabel`): an `LLabel` with the text, options,
position, size and `ORIGIN` of the ElkLabel. -/
def transformLabel (imp : ElkGraphImporter) (elklabel : LabelId) : LImportM LLabelId := do
  let lb ← elkLabel elklabel
  let llabel ← LayeredM.createLabel lb.text {
    props := ({} : PropertyMap).copyFrom lb.props
    position := ⟨lb.x, lb.y⟩
    size := ⟨lb.width, lb.height⟩
    internal := { origin := some (.elkLabel elklabel) } }
  imp.state.modify fun s => { s with labelMap := s.labelMap.insert elklabel llabel }
  return llabel

/-- Whether an ElkLabel is imported: not `NO_LAYOUT` and with a non-empty text. -/
private def isImportedLabel (l : LabelId) : LImportM Bool := do
  let lb ← elkLabel l
  return !(lb.props.getD CoreOptions.NO_LAYOUT false) && !lb.text.isEmpty

/-- `NORTH_SOUTH_PORTS` if the port side is not on the layout direction's axis. -/
private def northSouthPortProperty (gp : EnumSet GraphProperties) (layoutDirection : Direction) (side : PortSide) :
    EnumSet GraphProperties :=
  match layoutDirection with
  | .left | .right => if side == .north || side == .south then gp.insert .northSouthPorts else gp
  | .up | .down => if side == .east || side == .west then gp.insert .northSouthPorts else gp
  | .undefined => gp

/-- Rust `transform_port(elkport, lnode, graph_properties, layout_direction, port_constraints)`
(Java `transformPort`): a port of `lnode` with the ElkPort's options, position, size, side and
`ORIGIN`, `INSIDE_CONNECTIONS` from `ElkGraphAdapters.hasCompoundConnections`, initialised with
`LGraphUtil.initializePort` (anchor: `PORT_ANCHOR`), registered in `portMap`, and its labels.
Returns the updated graph properties (`NORTH_SOUTH_PORTS`) and the port. -/
def transformPort (imp : ElkGraphImporter) (elkport : PortId) (lnode : LNodeId) (gp : EnumSet GraphProperties)
    (layoutDirection : Direction) (portConstraints : PortConstraints) : LImportM (EnumSet GraphProperties × LPortId) := do
  let lport ← LayeredM.createPort
  setPortNode lport (some lnode)
  let pt ← elkPort elkport
  let (props, modelOrder) := copyOptions pt.props
  let anchor := pt.props.get CoreOptions.PORT_ANCHOR
  -- Java parity: non-external ports keep the model-provided side (possibly UNDEFINED)
  let portSide := pt.props.getD LayeredOptions.PORT_SIDE PortSide.undefined
  let insideConnections ← liftElk (ElkGraphAdapters.hasCompoundConnections elkport)
  modifyPort lport fun p =>
    let p := { p with props := props, position := ⟨pt.x, pt.y⟩, size := ⟨pt.width, pt.height⟩ }
    let p := p.setSide portSide
    { p with internal := { p.internal with
        origin := some (.elkPort elkport), insideConnections := insideConnections, modelOrder := modelOrder } }
  LGraphUtil.initializePort lport portConstraints layoutDirection anchor
  let gp := northSouthPortProperty gp layoutDirection (← getPort lport).side
  imp.state.modify fun s => { s with portMap := s.portMap.insert elkport lport }
  for label in pt.labels do
    if !(← isImportedLabel label) then continue
    let llabel ← transformLabel imp label
    modifyPort lport fun p => { p with labels := p.labels.push llabel }
  return (gp, lport)

/-- The node's `PORT_CONSTRAINTS` with `UNDEFINED` replaced by `FREE` (stored), and `NON_FREE_PORTS`
for constraints other than `FREE` (the shared prologue of Rust `transform_node`/`resolve_port`). -/
private def normalizePortConstraints (lnode : LNodeId) (gp : EnumSet GraphProperties) :
    LImportM (PortConstraints × EnumSet GraphProperties) := do
  let portConstraints := (← getNode lnode).props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined
  if portConstraints == .undefined then
    setNodeProp lnode LayeredOptions.PORT_CONSTRAINTS PortConstraints.free
    return (.free, gp)
  else if portConstraints != .free then
    return (portConstraints, gp.insert .nonFreePorts)
  else return (portConstraints, gp)

/-- Rust `transform_node(elknode, lgraph)` (Java `transformNode`): a layerless node of `lgraph`
with the ElkNode's options (`PARTITIONING_PARTITION` re-stored typed), position, size, `ORIGIN`,
`COMPOUND_NODE` (children or inside self loops), `modelOrder`; its ports (port model order by index
when needed, `NO_LAYOUT` ports skipped), labels, and the graph properties `NON_FREE_PORTS`,
`COMMENTS`, `HYPERNODES`/`HYPEREDGES` (hypernodes get `FREE` port constraints). -/
def transformNode (imp : ElkGraphImporter) (elknode : NodeId) (lgraph : LGraphId) : LImportM LNodeId := do
  let nd ← elkNode elknode
  let isHierarchical := nd.isHierarchical || (← withElk (hasInsideSelfLoopEdge · elknode))
  let (props, modelOrder) := copyOptions nd.props
  -- explicitly transfer PARTITIONING_PARTITION with the correct type
  let props := match nd.props.get CoreOptions.PARTITIONING_PARTITION with
    | some partition => props.set CoreOptions.PARTITIONING_PARTITION partition
    | none => props
  let lnode ← LayeredM.createNode lgraph {
    props := props
    position := ⟨nd.x, nd.y⟩
    size := ⟨nd.width, nd.height⟩
    internal := { origin := some (.elkNode elknode), compoundNode := isHierarchical, modelOrder := modelOrder } }
  modifyGraph lgraph fun g => { g with layerlessNodes := g.layerlessNodes.push lnode }
  imp.state.modify fun s => { s with nodeMap := s.nodeMap.insert elknode lnode }
  let direction ← LGraphUtil.getDirection lgraph
  let (portConstraints, gp) ← normalizePortConstraints lnode (← graphProperties lgraph)
  let mut gp := gp
  let assignPortModelOrder ← needsModelOrder imp elknode
  for h : portIndex in [0:nd.ports.size] do
    let port := nd.ports[portIndex]
    if assignPortModelOrder then setElementModelOrderForPort port portIndex
    if (← elkPort port).props.getD CoreOptions.NO_LAYOUT false then continue
    let (gp', _) ← transformPort imp port lnode gp direction portConstraints
    gp := gp'
  for label in nd.labels do
    if !(← isImportedLabel label) then continue
    let llabel ← transformLabel imp label
    modifyNode lnode fun n => { n with labels := n.labels.push llabel }
  if (← getNode lnode).props.getD LayeredOptions.COMMENT_BOX false then
    gp := gp.insert .comments
  if (← getNode lnode).props.getD LayeredOptions.HYPERNODE false then
    gp := (gp.insert .hypernodes).insert .hyperedges
    setNodeProp lnode LayeredOptions.PORT_CONSTRAINTS PortConstraints.free
  setGraphProperties lgraph gp
  return lnode

/-! ## Edges -/

/-- The end point part of Java `transformEdge(elkedge, elkparent, lgraph)` (Rust
`resolve_edge_end` + `create_port`): the `LPort` of an edge end. A port comes from `portMap` (the
`LPort` of a transformed port, the dummy's port of an external port). Any other end, a node or a
port that was not transformed (`NO_LAYOUT` ports, which `transformNode` skips), gets a new port of
the `LNode` of its node, `LGraphUtil.createPort(node, point, type, graph)` (source ports in the
edge's graph, target ports in the target node's graph; `endPoint` gives the section point and the
type). `none` when the node is outside the scope. elk-rs before `ea7bf845` transformed an untransformed
port on demand, so the edge kept the excluded port and moved it. -/
def resolvePort (imp : ElkGraphImporter) (shape : ConnectableId) (portType : PortType) (lgraph : LGraphId)
    (endPoint : LNodeId → LImportM (Option KVector × PortType) := fun _ => pure (none, portType)) :
    LImportM (Option LPortId) := do
  let node ← match shape with
    | .port port =>
      if let some existing := (← imp.state.get).portMap.get? port then return some existing
      let some parent := (← elkPort port).parent | return none
      pure parent
    | .node node => pure node
  let some lnode ← nodeFor imp node | return none
  -- Java parity: source ports in the edge's graph, target ports in the target node's graph
  let graphForPort ← if portType == .input then do pure ((← nodeGraph lnode).getD lgraph) else pure lgraph
  let (point, createType) ← endPoint lnode
  return some (← LGraphUtil.createPort lnode point createType graphForPort)

/-- `INSIDE_CONNECTIONS` for the end ports of an edge into the source's descendants (source port)
or from the target's descendants (target port), and for inside self loops (both). -/
private def markInsideConnections (sourceShape targetShape : ConnectableId) (insideSelfLoops : Bool)
    (sourcePort targetPort : LPortId) : LImportM Unit := do
  let some sourceNode ← withElk (ElkGraphUtil.connectableShapeToNode · sourceShape) | return
  let some targetNode ← withElk (ElkGraphUtil.connectableShapeToNode · targetShape) | return
  let sourceInside := (← withElk (ElkGraphUtil.isDescendant · targetNode sourceNode)) ||
    (insideSelfLoops && targetNode == sourceNode)
  let targetInside := (← withElk (ElkGraphUtil.isDescendant · sourceNode targetNode)) ||
    (insideSelfLoops && sourceNode == targetNode)
  if sourceInside then
    modifyPort sourcePort fun p => { p with internal := { p.internal with insideConnections := true } }
  if targetInside then
    modifyPort targetPort fun p => { p with internal := { p.internal with insideConnections := true } }

/-- The edge labels of Rust `transform_edge`: imported labels are added to the edge; `HEAD`/`TAIL`
placements add `END_LABELS`, `CENTER` adds `CENTER_LABELS` and is stored explicitly. -/
private def transformEdgeLabels (imp : ElkGraphImporter) (labels : Array LabelId) (ledge : LEdgeId)
    (gp : EnumSet GraphProperties) : LImportM (EnumSet GraphProperties) := do
  let mut gp := gp
  for label in labels do
    if !(← isImportedLabel label) then continue
    let llabel ← transformLabel imp label
    match (← getLabel llabel).props.getD LayeredOptions.EDGE_LABELS_PLACEMENT EdgeLabelPlacement.center with
    | .head | .tail => gp := gp.insert .endLabels
    | .center =>
      gp := gp.insert .centerLabels
      setLabelProp llabel LayeredOptions.EDGE_LABELS_PLACEMENT EdgeLabelPlacement.center
    modifyEdge ledge fun e => { e with labels := e.labels.push llabel }
  return gp

/-- Rust `transform_edge(elkedge, lgraph)` (Java `transformEdge`): an `LEdge` between the resolved
end ports (first source, first target; edges without one are skipped) with the edge's options
(without `JUNCTION_POINTS`, `NO_LAYOUT = false`), `ORIGIN`, registered in the origin store, its labels and
`COORDINATE_SYSTEM_ORIGIN`; updates `SELF_LOOPS`, `HYPEREDGES`, `END_LABELS`, `CENTER_LABELS` of
`lgraph`. Throws `UnsupportedGraphException` when an end point is outside the layout scope. -/
def transformEdge (imp : ElkGraphImporter) (elkedge : EdgeId) (lgraph : LGraphId) (elkparent : Option NodeId := none) :
    LImportM Unit := do
  checkEdgeValidity elkedge
  let edge ← elkEdge elkedge
  let some sourceShape := edge.sources[0]? | return
  let some targetShape := edge.targets[0]? | return
  -- Java: a port created for an end at a node with fixed port sides starts at the first section's start
  -- (end) point, made relative to `elkparent`; for an edge into a descendant of its source the source
  -- port is an input port shifted by the source node's position (elk-rs ignores the section)
  let section? ← match edge.sections[0]? with
    | some sec => pure (some (← liftElk (ElkM.getSection sec)))
    | none => pure none
  let sectionPoint (lnode : LNodeId) (x y : Float) : LImportM (Option KVector) := do
    let constraints := (← getNode lnode).props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined
    if !constraints.isSideFixed then return none
    let abs ← withElk (ElkUtil.toAbsolute · ⟨x, y⟩ edge.containingNode)
    return some (← withElk (ElkUtil.toRelative · abs elkparent))
  let sourceEnd (lnode : LNodeId) : LImportM (Option KVector × PortType) := do
    let some sec := section? | return (none, .output)
    let some point ← sectionPoint lnode sec.startX sec.startY | return (none, .output)
    let some elkSource ← withElk (ElkGraphUtil.connectableShapeToNode · sourceShape) | return (some point, .output)
    let some elkTarget ← withElk (ElkGraphUtil.connectableShapeToNode · targetShape) | return (some point, .output)
    if ← withElk (ElkGraphUtil.isDescendant · elkTarget elkSource) then
      let pos := (← getNode lnode).position
      return (some ⟨point.x + pos.x, point.y + pos.y⟩, .input)
    return (some point, .output)
  let targetEnd (lnode : LNodeId) : LImportM (Option KVector × PortType) := do
    let some sec := section? | return (none, .input)
    return (← sectionPoint lnode sec.endX sec.endY, .input)
  -- Java throws one exception for a missing source or target (elk-rs: two messages naming the edge id)
  let some sourcePort ← resolvePort imp sourceShape .output lgraph sourceEnd | throwEdgeEndNotFound elkedge
  let some targetPort ← resolvePort imp targetShape .input lgraph targetEnd | throwEdgeEndNotFound elkedge
  let insideSelfLoops := edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
  markInsideConnections sourceShape targetShape insideSelfLoops sourcePort targetPort
  let ledge ← LayeredM.createEdge
  setEdgeSource ledge (some sourcePort)
  setEdgeTarget ledge (some targetPort)
  let mut gp ← graphProperties lgraph
  -- Java parity: self loops and hyperedges are tracked while importing edges
  if (← get).edgeIsSelfLoop ledge then gp := gp.insert .selfLoops
  let sp ← getPort sourcePort
  let tp ← getPort targetPort
  if sp.incomingEdges.size > 1 || sp.outgoingEdges.size > 1 || tp.incomingEdges.size > 1 || tp.outgoingEdges.size > 1 then
    gp := gp.insert .hyperedges
  let (props, modelOrder) := copyOptions edge.props
  -- Java `ledge.setProperty(JUNCTION_POINTS, null)`: "Clear junction points, since they are
  -- recomputed from scratch" (the input edge's junction points are not copied)
  let props := props.remove LayeredOptions.JUNCTION_POINTS
  modifyEdge ledge fun e => { e with
    props := props.set CoreOptions.NO_LAYOUT false
    internal := { e.internal with origin := some (.elkEdge elkedge), modelOrder := modelOrder } }
  imp.ledges.modify fun m => m.insert elkedge ledge
  gp ← transformEdgeLabels imp edge.labels ledge gp
  -- Java: the original bend points (start, bends, end of the first section) when the interactive
  -- crossing minimiser or node placer needs them (elk-rs does not keep them)
  if let some sec := edge.sections[0]? then
    if !(← liftElk (ElkM.getSection sec)).bendPoints.isEmpty then
      let lgProps := (← getGraph lgraph).props
      let bendPointsRequired :=
        lgProps.getD LayeredOptions.CROSSING_MINIMIZATION_STRATEGY CrossingMinimizationStrategy.layerSweep == .interactive
          || lgProps.getD LayeredOptions.NODE_PLACEMENT_STRATEGY NodePlacementStrategy.brandesKoepf == .interactive
      if bendPointsRequired then
        let chain ← withElk (ElkUtil.createVectorChain · sec)
        modifyEdge ledge fun e => { e with internal := { e.internal with originalBendpoints := some (ledge.idx, chain) } }
  let st ← imp.state.get
  if let (some topLevelElkGraph, some topLevelLGraph) := (st.topLevelElkGraph, st.topLevelLGraph) then
    let coordOrigin ← findCoordinateSystemOrigin imp elkedge topLevelElkGraph topLevelLGraph
    modifyEdge ledge fun e => { e with internal := { e.internal with coordinateSystemOrigin := coordOrigin } }
  setGraphProperties lgraph gp

/-! ## External ports -/

/-- The external port dummy's labels (Rust `transform_external_port` label loop): imported labels
are added to the dummy port; unless the graph places port labels inside, their width (east/west)
or height (north/south) becomes the part inside the node for fixed port labels, else `0`. -/
private def transformExternalPortLabels (imp : ElkGraphImporter) (labels : Array LabelId) (dummyPort : Option LPortId)
    (portSize : KVector) (portSide : PortSide) (insidePortLabels portLabelsFixed : Bool) : LImportM Unit := do
  for label in labels do
    let lb ← elkLabel label
    if lb.props.getD CoreOptions.NO_LAYOUT false || lb.text.isEmpty then continue
    let llabel ← transformLabel imp label
    if let some dp := dummyPort then
      modifyPort dp fun p => { p with labels := p.labels.push llabel }
    if !insidePortLabels then
      let insidePart :=
        if portLabelsFixed then ElkUtil.computeInsidePart ⟨lb.x, lb.y⟩ ⟨lb.width, lb.height⟩ portSize fl0p0 portSide
        else fl0p0
      modifyLabel llabel fun l =>
        match portSide with
        | .east | .west => { l with size := { l.size with x := insidePart } }
        | .north | .south => { l with size := { l.size with y := insidePart } }
        | .undefined => l

/-- Rust `transform_external_port(elkgraph, lgraph, elkport)` (Java `transformExternalPort`): the
external port dummy (`LGraphUtil.createExternalPortDummy`; a missing `PORT_BORDER_OFFSET` is
inferred and stored on the ElkPort, as is a side chosen by the dummy creation) with `ORIGIN`,
outside port labels, `connectedToExternalNodes`, the port labels and the parent's label spacings;
added to `lgraph` and registered as the port's `LPort`. -/
def transformExternalPort (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) (elkport : PortId) :
    LImportM Unit := do
  let port ← elkPort elkport
  let portSide := port.props.getD LayeredOptions.PORT_SIDE PortSide.undefined
  let portPosition : KVector := ⟨port.x + port.width / fl2p0, port.y + port.height / fl2p0⟩
  let portSize : KVector := ⟨port.width, port.height⟩
  let some netFlow ← withElk (calculateExternalPortNetFlow · elkport)
    | throwIllegalState "port must have a parent node"
  let graphNode ← elkNode elkgraph
  let portConstraints := graphNode.props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined
  let layoutDirection ← LGraphUtil.getDirection lgraph
  let graphSize : KVector := ⟨graphNode.width, graphNode.height⟩
  if !port.props.has LayeredOptions.PORT_BORDER_OFFSET then
    -- port coordinates (0, 0) default to offset 0 to make the common case frustration-free
    let portBorderOffset ← if port.x == fl0p0 && port.y == fl0p0 then pure fl0p0
      else withElk (ElkUtil.calcPortOffset · elkport portSide)
    liftElk (ElkM.modifyPort elkport fun p => { p with props := p.props.set LayeredOptions.PORT_BORDER_OFFSET portBorderOffset })
  let holder := (← elkPort elkport).props
  let (dummy, holder) ← LGraphUtil.createExternalPortDummy holder portConstraints portSide netFlow (some graphSize)
    portPosition portSize layoutDirection lgraph
  liftElk (ElkM.modifyPort elkport fun p => { p with props := holder })
  modifyNode dummy fun n => { n with
    internal := { n.internal with origin := some (.elkPort elkport) }
    props := n.props.set CoreOptions.PORT_LABELS_PLACEMENT PortLabelPlacement.outsideSet }
  let dummyPort := (← getNode dummy).ports[0]?
  if let some dp := dummyPort then
    let some connected ← withElk (isConnectedToExternalNodes · elkport)
      | throwIllegalState "port must have a parent node"
    modifyPort dp fun p => { p with connectedToExternalNodes := connected }
  let portLabelPlacement := graphNode.props.getD CoreOptions.PORT_LABELS_PLACEMENT PortLabelPlacement.outsideSet
  transformExternalPortLabels imp port.labels dummyPort portSize portSide
    (portLabelPlacement.contains .inside) (PortLabelPlacement.isFixed portLabelPlacement)
  -- the spacings that apply to the labels are those of the parent graph; Java reads them through
  -- `elkgraph.getParent()`, so a layout root (no parent) with external ports fails with a
  -- `NullPointerException` (elk-rs skips the copy)
  let some parent := graphNode.parent
    | throwNullPointer ("Cannot invoke \"org.eclipse.elk.graph.ElkNode.getProperty(" ++
        "org.eclipse.elk.graph.properties.IProperty)\" because the return value of " ++
        "\"org.eclipse.elk.graph.ElkNode.getParent()\" is null")
  do
    let parentProps := (← elkNode parent).props
    let horizontal := parentProps.getD LayeredOptions.SPACING_LABEL_PORT_HORIZONTAL fl1p0
    let vertical := parentProps.getD LayeredOptions.SPACING_LABEL_PORT_VERTICAL fl1p0
    let labelLabel := parentProps.getD LayeredOptions.SPACING_LABEL_LABEL fl0p0
    modifyNode dummy fun n => { n with props :=
      ((n.props.set LayeredOptions.SPACING_LABEL_PORT_HORIZONTAL horizontal).set
        LayeredOptions.SPACING_LABEL_PORT_VERTICAL vertical).set LayeredOptions.SPACING_LABEL_LABEL labelLabel }
  modifyGraph lgraph fun g => { g with layerlessNodes := g.layerlessNodes.push dummy }
  if let some dp := dummyPort then
    imp.state.modify fun s => { s with portMap := s.portMap.insert elkport dp }

/-! ## Graph import -/

/-- Rust `should_skip_node(node)`: `NO_LAYOUT`. -/
private def shouldSkipNode (node : NodeId) : LImportM Bool := do
  return (← elkNode node).props.getD CoreOptions.NO_LAYOUT false

/-- The model order step shared by the node loops of Rust `import_flat_graph_nodes` and
`import_hierarchical_graph`: assigns the next index (and records the cycle breaking group id)
when the child needs a model order. -/
private def assignNodeModelOrder (imp : ElkGraphImporter) (child : NodeId) (index : Int) (groups : Std.HashSet Int) :
    LImportM (Int × Std.HashSet Int) := do
  if !(← needsModelOrder imp child) then return (index, groups)
  setElementModelOrderForNode child index
  let props := (← elkNode child).props
  let groups := if props.has LayeredOptions.GROUP_MODEL_ORDER_CYCLE_BREAKING_ID then
      match props.get LayeredOptions.GROUP_MODEL_ORDER_CYCLE_BREAKING_ID with
      | some groupId => groups.insert groupId
      | none => groups
    else groups
  return (index + 1, groups)

/-- Stores `MAX_MODEL_ORDER_NODES` and `CB_NUM_MODEL_ORDER_GROUPS`. -/
private def setModelOrderCounts (lgraph : LGraphId) (index : Int) (groups : Std.HashSet Int) : LImportM Unit :=
  modifyGraph lgraph fun g => { g with internal := { g.internal with
    maxModelOrderNodes := index, cbNumModelOrderGroups := groups.size } }

/-- Rust `import_flat_graph_nodes(elkgraph, lgraph)`: the children that are laid out, with model
orders. -/
def importFlatGraphNodes (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) : LImportM Unit := do
  clearParentModelOrder imp
  let mut index : Int := 0
  let mut groups : Std.HashSet Int := {}
  for child in (← elkNode elkgraph).children do
    if ← shouldSkipNode child then continue
    (index, groups) ← assignNodeModelOrder imp child index groups
    discard <| transformNode imp child lgraph
  setModelOrderCounts lgraph index groups

/-- The graph an edge of Rust `import_flat_graph_edges` is placed in: the inside of the source for
inside self loops and edges into the source's descendants, the inside of the target for edges
from its descendants, else `lgraph` (also when that node has no nested graph). -/
private def edgeParentLGraph (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId)
    (sourceNode targetNode : NodeId) (isInsideSelfLoop : Bool) : LImportM (NodeId × LGraphId) := do
  let parentElkGraph ←
    if isInsideSelfLoop || (← withElk (ElkGraphUtil.isDescendant · targetNode sourceNode)) then pure sourceNode
    else if ← withElk (ElkGraphUtil.isDescendant · sourceNode targetNode) then pure targetNode
    else pure elkgraph
  match ← nodeFor imp parentElkGraph with
  | some parentLNode => return (parentElkGraph, (← getNode parentLNode).nestedGraph.getD lgraph)
  | none => return (parentElkGraph, lgraph)

/-- The inside self loops of `elkgraph` that are contained in its parent (second loop of Java
`importFlatGraph`). Java calls `ElkGraphUtil.getSourceNode` on every edge of the parent, so a
hyperedge there fails with `IllegalArgumentException("Passed edge is not 'simple'.")` (elk-rs and
elk-lean before EXT skipped it). -/
private def importParentInsideSelfLoops (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) :
    LImportM Unit := do
  let some parentGraph := (← elkNode elkgraph).parent | return
  for e in (← elkNode parentGraph).containedEdges do
    let edge ← elkEdge e
    if edge.sources.size != 1 || edge.targets.size != 1 then
      throwIllegalArgument "Passed edge is not 'simple'."
    let some sourceNode ← withElk (firstNode · edge.sources) | continue
    let isSelfLoop ← withElk (ElkGraphUtil.isSelfloop · e)
    if sourceNode != elkgraph || !isSelfLoop then continue
    let insideSelfLoopsEnabled := (← elkNode sourceNode).props.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false
    if insideSelfLoopsEnabled && edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false then
      transformEdge imp e lgraph (some elkgraph)

/-- The edge loop of Java `importFlatGraph(elkgraph, lgraph)`: for every contained edge (edge model
order by index when needed) `ElkGraphUtil.getSourceNode/getTargetNode` (Java
`IllegalArgumentException("Passed edge is not 'simple'.")` unless it has exactly one source and one
target), then the edge is transformed only if it is not `NO_LAYOUT`, not an inside self loop and
connects two children of `elkgraph` or a child with `elkgraph` itself (exclusive or). Other edges
(into a child's descendants, or between descendants) belong to no layout run of this graph and are
left alone without an error; the end nodes' `NO_LAYOUT` is not checked, so an edge to a skipped
child fails in `transformEdge` (Java's "could not be found" exception). Then the inside self loops
of `elkgraph` contained in its parent. elk-rs instead imports every contained edge whose ends are
laid out (placing edges into descendants in their nested graphs) and throws for ends outside the
layout scope. -/
def importFlatGraphEdgesJava (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) : LImportM Unit := do
  let graphNode ← elkNode elkgraph
  let needsEdgeModelOrder := needsModelOrderBasedOnParent graphNode.props
  let mut edgeModelOrderIndex : Int := 0
  for e in graphNode.containedEdges do
    if needsEdgeModelOrder then
      setElementModelOrderForEdge e edgeModelOrderIndex
      edgeModelOrderIndex := edgeModelOrderIndex + 1
    let edge ← elkEdge e
    if edge.sources.size != 1 || edge.targets.size != 1 then
      throwIllegalArgument "Passed edge is not 'simple'."
    let some source ← withElk (firstNode · edge.sources) | continue
    let some target ← withElk (firstNode · edge.targets) | continue
    let enableInsideSelfLoops := (← elkNode source).props.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false
    let isToBeLaidOut := !edge.props.getD CoreOptions.NO_LAYOUT false
    let isInsideSelfLoop := enableInsideSelfLoops && (← withElk (ElkGraphUtil.isSelfloop · e)) &&
      edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
    let sourceParent := (← elkNode source).parent
    let targetParent := (← elkNode target).parent
    let connectsSiblings := sourceParent == some elkgraph && sourceParent == targetParent
    let connectsToGraph := (sourceParent == some elkgraph && target == elkgraph) !=
      (targetParent == some elkgraph && source == elkgraph)
    if isToBeLaidOut && !isInsideSelfLoop && (connectsToGraph || connectsSiblings) then
      transformEdge imp e lgraph (some elkgraph)
  importParentInsideSelfLoops imp elkgraph lgraph

/-- Java `importFlatGraph(elkgraph, lgraph)`: nodes, then `importFlatGraphEdgesJava`. -/
def importFlatGraph (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) : LImportM Unit := do
  importFlatGraphNodes imp elkgraph lgraph
  importFlatGraphEdgesJava imp elkgraph lgraph

/-- Rust `uses_elk_layered` of `import_hierarchical_graph`: no `ALGORITHM`, or one that the layered
algorithm id ends with (trimmed). -/
private def usesElkLayered (props : PropertyMap) : Bool :=
  match props.get CoreOptions.ALGORITHM with
  | some algorithmId => LayeredOptions.ALGORITHM_ID.endsWith algorithmId.trimAscii.toString
  | none => true

/-- Whether the edge loops of Java's `importHierarchicalGraph` visit a child of a visited graph:
`usesElkLayered` and `HIERARCHY_HANDLING == INCLUDE_CHILDREN` as `RecursiveGraphLayoutEngine` leaves
it (`INHERIT` resolved against the visited parent, i.e. included; a child with an `ALGORITHM` whose
resolved algorithm differs is switched to `SEPARATE_CHILDREN`, and a `NO_LAYOUT` node has no resolved
algorithm, so a `NO_LAYOUT` child with any `ALGORITHM` is separate). A `NO_LAYOUT` child without
`ALGORITHM` stays included, so the edges inside it are visited although its children were not
transformed. -/
private def partOfSameLayoutRun (props : PropertyMap) : Bool :=
  let handling := props.getD LayeredOptions.HIERARCHY_HANDLING HierarchyHandling.inherit
  usesElkLayered props && (handling == .includeChildren || handling == .inherit) &&
    !(props.getD CoreOptions.NO_LAYOUT false && props.has CoreOptions.ALGORITHM)

/-- Whether a child of a hierarchical import gets a nested graph in the same run (Rust
`import_hierarchical_graph`): laid out by layered, `INCLUDE_CHILDREN` (or `INHERIT`) hierarchy
handling, and children or inside self loops. -/
private def nestsInSameRun (child : NodeId) : LImportM Bool := do
  let childNode ← elkNode child
  let hasChildren := !childNode.children.isEmpty
  let hasInsideSelfLoops ← withElk (hasInsideSelfLoopEdge · child)
  let childHierarchyHandling := childNode.props.getD LayeredOptions.HIERARCHY_HANDLING HierarchyHandling.inherit
  -- Java resolves a child's INHERIT against the parent's INCLUDE_CHILDREN; this importer only
  -- recurses under INCLUDE_CHILDREN, so INHERIT counts as enabled
  let hasHierarchyHandlingEnabled := childHierarchyHandling == .includeChildren || childHierarchyHandling == .inherit
  return usesElkLayered childNode.props && hasHierarchyHandlingEnabled && (hasChildren || hasInsideSelfLoops)

/-- The nested graph Java `importHierarchicalGraph` creates for a child that is laid out by
layered in the same run (`nestsInSameRun`): `DIRECTION` of the parent level, the `SPACING_BASE_VALUE`
spacings of the child's own options (`applySpacingBaseValue`), port sides and minimum size when it
has size constraints. -/
private def createNestedGraph (child : NodeId) (parentGraphDirection : Direction) : LImportM (Option LGraphId) := do
  if !(← nestsInSameRun child) then return none
  let childNode ← elkNode child
  let nested ← createLGraph child
  setGraphProp nested LayeredOptions.DIRECTION parentGraphDirection
  applySpacingBaseValue nested
  if ← shouldCalculateMinimumGraphSize child then
    for port in childNode.ports do
      ensureDefinedPortSide nested port
    calculateMinimumGraphSize child nested
  return some nested

/-- The node model orders of Java's `importHierarchicalGraph`: one index over the whole hierarchy in
Java's breadth-first order (the top-level graph's children, then the children of every polled node
that gets a nested graph in the same run), assigned when a node is polled and before its `NO_LAYOUT`
check (so excluded nodes use up an index; their children are not visited). Returns the count and the
cycle breaking group ids, which Java stores as `MAX_MODEL_ORDER_NODES`/`CB_NUM_MODEL_ORDER_GROUPS`
on the top-level graph only (elk-rs: per level from `0`, every level storing its own counts). -/
private def assignHierarchicalNodeModelOrders (imp : ElkGraphImporter) (elkgraph : NodeId) :
    LImportM (Int × Std.HashSet Int) := do
  clearParentModelOrder imp
  let mut index : Int := 0
  let mut groups : Std.HashSet Int := {}
  let mut queue : Array NodeId := (← elkNode elkgraph).children
  let mut head := 0
  while h : head < queue.size do
    let node := queue[head]
    head := head + 1
    (index, groups) ← assignNodeModelOrder imp node index groups
    if ← shouldSkipNode node then continue
    if ← nestsInSameRun node then
      queue := queue ++ (← elkNode node).children
  return (index, groups)

/-- The edge model orders of Java's `importHierarchicalGraph`: one index over the whole hierarchy, the
graphs in Java's breadth-first order (the top-level graph, then the children of every visited graph
that are laid out by layered in the same run), and only when the *top-level* graph needs model orders
(`needsModelOrderBasedOnParent(elkgraph)` with Java's top-level `elkgraph`; elk-rs: per level from
`0`, decided by each level). Edges of a nested graph whose top-level graph does not need model orders
get none, so `SortByInputModelProcessor` hits Java's unboxing `NullPointerException` there. -/
private def assignHierarchicalEdgeModelOrders (elkgraph : NodeId) : LImportM Unit := do
  if !needsModelOrderBasedOnParent (← elkNode elkgraph).props then return
  let mut index : Int := 0
  let mut queue : Array NodeId := #[elkgraph]
  let mut head := 0
  while h : head < queue.size do
    let graph := queue[head]
    head := head + 1
    let graphNode ← elkNode graph
    for e in graphNode.containedEdges do
      setElementModelOrderForEdge e index
      index := index + 1
    let handling := graphNode.props.getD LayeredOptions.HIERARCHY_HANDLING HierarchyHandling.inherit
    if graph == elkgraph || handling == .includeChildren || handling == .inherit then
      for child in graphNode.children do
        if partOfSameLayoutRun (← elkNode child).props then
          queue := queue.push child

/-- The edge loop of Java's `importHierarchicalGraph`, run after every node of the hierarchy is
transformed: the graphs in Java's breadth-first order (the top-level graph, then the children of every
visited graph that are laid out by layered in the same run, whether or not they are laid out or got a
nested graph), and per graph its contained edges in order: Java's `checkEdgeValidity`, edges that are
`NO_LAYOUT` or have a `NO_LAYOUT` end node are skipped, the others are placed by `edgeParentLGraph`
and transformed (an end outside the layout scope, e.g. inside a `NO_LAYOUT` compound node, is Java's
"could not be found" `UnsupportedGraphException`). Inside self loops are placed into their node's
nested graph by the loop of the graph containing them (no separate collection from the parent).
elk-rs imports a level's edges right after its nodes, nested levels first. -/
private def importHierarchicalEdges (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) :
    LImportM Unit := do
  let mut queue : Array NodeId := #[elkgraph]
  let mut head := 0
  while h : head < queue.size do
    let graph := queue[head]
    head := head + 1
    let graphNode ← elkNode graph
    for e in graphNode.containedEdges do
      checkEdgeValidity e
      let edge ← elkEdge e
      let some sourceNode ← withElk (firstNode · edge.sources) | continue
      let some targetNode ← withElk (firstNode · edge.targets) | continue
      let sourceProps := (← elkNode sourceNode).props
      if edge.props.getD CoreOptions.NO_LAYOUT false || sourceProps.getD CoreOptions.NO_LAYOUT false ||
          (← elkNode targetNode).props.getD CoreOptions.NO_LAYOUT false then continue
      let isInsideSelfLoop := (← withElk (ElkGraphUtil.isSelfloop · e)) &&
        sourceProps.getD CoreOptions.INSIDE_SELF_LOOPS_ACTIVATE false && edge.props.getD CoreOptions.INSIDE_SELF_LOOPS_YO false
      let (parentElkGraph, parentLGraph) ← edgeParentLGraph imp graph lgraph sourceNode targetNode isInsideSelfLoop
      transformEdge imp e parentLGraph (some parentElkGraph)
    let handling := graphNode.props.getD LayeredOptions.HIERARCHY_HANDLING HierarchyHandling.inherit
    if graph == elkgraph || handling == .includeChildren || handling == .inherit then
      for child in graphNode.children do
        if partOfSameLayoutRun (← elkNode child).props then
          queue := queue.push child

/-- The node loop of Java `importHierarchicalGraph(elkgraph, lgraph)`: one breadth-first queue over
the hierarchy (the top-level graph's children, then the children of every polled node that gets a
nested graph in the same run, appended when that node is transformed). A polled node that is not
`NO_LAYOUT` gets its nested graph first (`createNestedGraph`, `DIRECTION` of the top-level graph),
is transformed into the nested graph of its parent's `LNode` (the top-level `lgraph` for the
top-level children) and linked to its nested graph (`COMPOUND_NODE`, parent/nested links). Model
orders were assigned beforehand in the same order (`assignHierarchicalNodeModelOrders`); the edges
follow once all nodes exist (`importHierarchicalEdges`). elk-rs recurses depth first (a child's
nested graph is imported right after its node), which creates the same nodes per graph in the same
order but numbers the `LNode`s and `LGraph`s of the arena differently (agent HMO). -/
def importHierarchicalGraph (imp : ElkGraphImporter) (elkgraph : NodeId) (lgraph : LGraphId) : LImportM Unit := do
  clearParentModelOrder imp
  let parentGraphDirection ← LGraphUtil.getDirection lgraph
  let mut queue : Array NodeId := (← elkNode elkgraph).children
  let mut head := 0
  while h : head < queue.size do
    let child := queue[head]
    head := head + 1
    if ← shouldSkipNode child then continue
    let nested ← createNestedGraph child parentGraphDirection
    let parentLGraph ← match (← elkNode child).parent with
      | some parent =>
        match ← nodeFor imp parent with
        | some parentLNode => pure ((← getNode parentLNode).nestedGraph.getD lgraph)
        | none => pure lgraph
      | none => pure lgraph
    let lnode ← transformNode imp child parentLGraph
    if let some nestedGraph := nested then
      -- Java sets `MAX_MODEL_ORDER_NODES` only on the top-level graph of a hierarchical import
      modifyGraph nestedGraph fun g =>
        { g with parentNode := some lnode, internal := { g.internal with maxModelOrderNodesNull := true } }
      modifyNode lnode fun n => { n with
        nestedGraph := some nestedGraph, internal := { n.internal with compoundNode := true } }
      ensureNoModelOrderStrategies lnode nestedGraph
      queue := queue ++ (← elkNode child).children

/-- Java `importGraph(elkgraph)` (Rust `import_graph`): creates the top-level `LGraph`, defines the
sides of the graph's ports, transforms them into external port dummies when the graph has external
ports, computes the minimum graph size, adds `PARTITIONS` when partitioning is active, applies the
`SPACING_BASE_VALUE` spacings (`applySpacingBaseValue`), and imports the graph hierarchically
(`INCLUDE_CHILDREN`) or flat. -/
def importGraph (imp : ElkGraphImporter) (elkgraph : NodeId) : LImportM LGraphId := do
  let lgraph ← createLGraph elkgraph
  imp.state.modify fun s => { s with topLevelElkGraph := some elkgraph, topLevelLGraph := some lgraph }
  let graphNode ← elkNode elkgraph
  let ports := graphNode.ports
  for port in ports do
    ensureDefinedPortSide lgraph port
  let gp ← graphProperties lgraph
  let gp ← withElk (checkExternalPorts · elkgraph gp)
  setGraphProperties lgraph gp
  if gp.contains .externalPorts then
    for port in ports do
      transformExternalPort imp elkgraph lgraph port
  if ← shouldCalculateMinimumGraphSize elkgraph then
    calculateMinimumGraphSize elkgraph lgraph
  if (← getGraph lgraph).props.getD CoreOptions.PARTITIONING_ACTIVATE false then
    setGraphProperties lgraph ((← graphProperties lgraph).insert .partitions)
  applySpacingBaseValue lgraph
  let hierarchyHandling := (← elkNode elkgraph).props.getD LayeredOptions.HIERARCHY_HANDLING HierarchyHandling.inherit
  if hierarchyHandling == .includeChildren then
    let (index, groups) ← assignHierarchicalNodeModelOrders imp elkgraph
    assignHierarchicalEdgeModelOrders elkgraph
    importHierarchicalGraph imp elkgraph lgraph
    importHierarchicalEdges imp elkgraph lgraph
    setModelOrderCounts lgraph index groups
  else importFlatGraph imp elkgraph lgraph
  return lgraph

/-- `applyLayout(lgraph)`: `ElkGraphLayoutTransferrer.applyLayout` with the arena of `LImportM`,
the importer's `ledges` and the ElkNode the graph was imported from (`LGraphInternals.origin`;
nothing happens for a graph without an ElkNode origin, like the Rust transferrer). -/
def applyLayout (imp : ElkGraphImporter) (lgraph : LGraphId) : LImportM Unit := do
  let a ← get
  let ledges ← imp.ledges.get
  match (a.graph lgraph).internal.origin with
  | some (.elkNode root) => liftElk (ElkGraphLayoutTransferrer.applyLayout a ledges lgraph root)
  | _ => pure ()

end ElkGraphImporter

end Elk.Alg.Layered.Graph.Transform
