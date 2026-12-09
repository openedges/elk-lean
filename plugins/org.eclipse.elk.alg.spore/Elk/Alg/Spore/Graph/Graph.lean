import Std.Data.HashMap
import Elk.Graph.Properties
import Elk.Core.Util.JavaHashSet
import Elk.Alg.Common.Geometry.TEdge
import Elk.Alg.Common.Geometry.Tree
import Elk.Alg.Common.Spore.Node
import Elk.Alg.Common.Spore.InternalProperties
import Elk.Alg.Spore.Options.CompactionStrategy
import Elk.Alg.Spore.Options.SpanningTreeCostFunction
import Elk.Alg.Spore.Options.TreeConstructionStrategy
/-!
# `org.eclipse.elk.alg.spore.graph.Graph`

Port of `graph/graph.rs` (elk-rs) and `Graph.java`: the algorithm-internal graph of the SPOrE
algorithms. Vertices are an arena (`vertices`), referred to by index (`preferredRootIndex`); the
vertex at index `i` has the identity `Node.id = i + 1` (Java: the `Node` object and its
`originalVertex` object), see `numberVertices`. The spanning tree is the value tree of `alg.common`
(`Tree Node`) whose nodes are copies of the vertices (Java: the same objects), copied back by
`syncVerticesFromTree` through their identity.

The graph lives in the algorithm's own monad, `SporeM = StateRefT Graph IO` (see `SporePhases`).

Order: `tEdges` (Java `Set<TEdge>`, a `HashSet`) is a `JavaHashSet` with Java's iteration order
(see `BowyerWatsonTriangulation`, `NaiveMinST`); elk-rs' set had a random order.
-/
namespace Elk.Alg.Spore.Graph

open Elk Elk.Graph Elk.Core.Math Elk.Alg.Common Elk.Alg.Common.Spore Elk.Alg.Spore.Options

/-- `org.eclipse.elk.alg.spore.graph.Graph`. -/
structure Graph where
  /-- Property holder (`DEBUG_SVG`, `OVERLAPS_EXISTED`). -/
  props : PropertyMap := {}
  /-- The vertices (nodes) of the graph. -/
  vertices : Array Node := #[]
  /-- The edges of the structure phase (`None` until the first structure phase ran). -/
  tEdges : Option (Elk.Core.Util.JavaHashSet TEdge) := none
  /-- The tree construction strategy (phase 2). -/
  treeConstructionStrategy : TreeConstructionStrategy
  /-- The spanning tree (phase 2 result). -/
  tree : Option (Tree Node) := none
  /-- The compaction strategy (phase 3). -/
  compactionStrategy : CompactionStrategy
  /-- The cost function of the spanning tree construction. -/
  costFunction : SpanningTreeCostFunction
  /-- Index into `vertices` of the preferred root node. -/
  preferredRootIndex : Option Nat := none
  /-- Whether the compaction is restricted to orthogonal translations. -/
  orthogonalCompaction : Bool := false

namespace Graph

/-- `Graph::new(cost_function, tree_construction_strategy, compaction_strategy)`. -/
def new (costFunction : SpanningTreeCostFunction) (treeConstructionStrategy : TreeConstructionStrategy)
    (compactionStrategy : CompactionStrategy) : Graph :=
  { treeConstructionStrategy, compactionStrategy, costFunction }

/-- Gives the vertex at index `i` the identity `i + 1` (`Node.id`): the vertices are distinct Java
objects, and so are their `originalVertex` objects. -/
def numberVertices (g : Graph) : Graph :=
  { g with vertices := g.vertices.mapIdx fun i n => { n with id := i + 1 } }

/-- Java `Map<KVector, Node>` of the vertices' `originalVertex` objects (`MinSTPhase.nodeMap`, the
nodes of `ElkGraphImporter.nodeMap`): key object ↦ index into `vertices`, with Java's key test
(`KVectorObj`: the same object, or equal coordinates and hash code). A later vertex whose key
matches an earlier one replaces its value (`put`); the vertices of a graph made by the importer are
pairwise distinct keys. -/
def vertexIndexMap (g : Graph) : Std.HashMap KVectorObj Nat := Id.run do
  let mut m : Std.HashMap KVectorObj Nat := Std.HashMap.emptyWithCapacity g.vertices.size
  let mut idx := 0
  for node in g.vertices do
    m := m.insert node.originalVertexObj idx
    idx := idx + 1
  return m

/-- `preferred_root()`. -/
def preferredRoot (g : Graph) : Option Node :=
  g.preferredRootIndex.bind fun idx => g.vertices[idx]?

/-- `sync_vertices_from_tree`: copies `vertex` and `rect` of every tree node back to the vertex
with the same identity (`Node.id = index + 1`; Java's tree holds the vertex objects themselves, so
the phases move the vertices directly). Tree nodes without an identity of this graph are skipped.
No-op without a tree. -/
def syncVerticesFromTree (g : Graph) : Graph :=
  match g.tree with
  | none => g
  | some tree => Id.run do
    let mut vertices := g.vertices
    for n in tree.preorder do
      if n.id != 0 && n.id ≤ vertices.size then
        vertices := vertices.modify (n.id - 1) fun v => { v with vertex := n.vertex, rect := n.rect }
    return { g with vertices }

/-- `get_property(property)` (stored value, else the property default). -/
def getProperty {α : Type} [PropCodec α] (g : Graph) (p : Property α) : Option α := g.props.get p

/-- `set_property(property, Some(value))`. -/
def setProperty {α : Type} [PropCodec α] (g : Graph) (p : Property α) (v : α) : Graph :=
  { g with props := g.props.set p v }

end Graph

end Elk.Alg.Spore.Graph
