/-!
# Incremental pivots of the network simplex (elk-rs `incremental_pivots.rs`)

After each pivot, `NetworkSimplex.exchange` in ELK Java numbers the whole spanning tree again and
computes every cut value again. `leaveEdge` scans the tree edges from the start, and `enterEdge`
scans every edge. A pivot thus costs O(nodes + edges). Graphs with many long edges need many
pivots (openedges/elk-rs#6).

`Pivots` makes the same pivots as Java: the same leaving edge and the same entering edge, so the
result is the same layers. It keeps the bookkeeping up to date the way Graphviz `ns.c` does:

* Cut values change only on the fundamental cycle of the entering edge (Graphviz `treeupdate`).
* Postorder numbers change only in the subtree of the top node of that cycle (Graphviz
  `dfs_range`). Only the nodes on the cycle are traversed again. A subtree off the cycle keeps its
  nodes and their order, so its numbers move by the same amount, or stay.
* The leaving edge is the first tree edge with a negative cut value in the insertion order of
  Java's `LinkedHashSet`. The tree edges with a negative cut value are kept in an ordered set
  (`PositionSet`), keyed by that order.
* The entering edge is searched among the edges of the smaller of the two components.
* Java moves the component that is not the head. Only the smaller component is moved here. When
  that is the head, it moves the opposite way, and the shift of all nodes that makes up the
  difference is added at the end.

`NetworkSimplex` uses this only when every cut value is an exact integer and the tree spans every
node. Otherwise it keeps the Java computation.
-/

namespace Elk.Alg.Common.NetworkSimplex

/-- `NetworkSimplex.FUZZY_ST_ZERO`: small value below zero, used to check
whether cut values are negative despite floating point imprecision. -/
def FUZZY_ST_ZERO : Float := -1e-10

/-- `Integer.MAX_VALUE` / `i32::MAX`. -/
def I32_MAX : Int := 2147483647

/-- Rust `NO_EDGE` (`usize::MAX`): the parent edge of the root (node 0). Edge ids stay below it. -/
def NO_EDGE : Nat := 4294967295

-- ================================== PositionSet =============================================

/-- Rust `BTreeSet<usize>` of the positions of the tree edges with a negative cut value: a bitmap
with one bit per position and summary levels above it (bit `i` of a word of `levels[k + 1]` is set
iff word `i` of `levels[k]` is not zero). The last level is one word. Positions grow by one per
pivot, so the set grows by adding levels. -/
structure PositionSet where
  /-- `levels[0]` holds one bit per position; level `k` has `32 ^ (levels.size - 1 - k)` words. -/
  levels : Array (Array UInt32) := #[#[0]]
  /-- `32 ^ levels.size`: the positions the set can hold. -/
  cap : Nat := 32

namespace PositionSet

/-- An empty set for positions below `n` (it grows when a larger position is added). -/
def empty (n : Nat) : PositionSet := Id.run do
  let mut count := 1
  let mut cap := 32
  while cap < n do
    count := count + 1
    cap := cap * 32
  let mut levels : Array (Array UInt32) := Array.mkEmpty count
  for k in [0:count] do
    levels := levels.push (Array.replicate (32 ^ (count - 1 - k)) 0)
  return { levels, cap }

/-- Adds levels until the set can hold position `p`. -/
private def grow (s : PositionSet) (p : Nat) : PositionSet := Id.run do
  let mut levels := s.levels
  let mut cap := s.cap
  while cap <= p do
    let count := levels.size
    let topNonZero := levels[count - 1]![0]! != 0
    for k in [0:count] do
      let words := 32 ^ (count - k)
      levels := levels.modify k fun a => a ++ Array.replicate (words - a.size) 0
    levels := levels.push #[if topNonZero then 1 else 0]
    cap := cap * 32
  return { levels, cap }

/-- `BTreeSet::insert`. -/
def insert (s : PositionSet) (p : Nat) : PositionSet := Id.run do
  let s := if p < s.cap then s else grow s p
  let cap := s.cap
  let mut levels := s.levels
  let mut i := p
  for k in [0:levels.size] do
    let w := i >>> 5
    let bit : UInt32 := 1 <<< (i &&& 31).toUInt32
    let old := levels[k]![w]!
    levels := levels.modify k (·.set! w (old ||| bit))
    if old != 0 then
      break
    i := w
  return { levels, cap }

/-- `BTreeSet::remove`. -/
def erase (s : PositionSet) (p : Nat) : PositionSet := Id.run do
  if p >= s.cap then
    return s
  let cap := s.cap
  let mut levels := s.levels
  let mut i := p
  for k in [0:levels.size] do
    let w := i >>> 5
    let bit : UInt32 := 1 <<< (i &&& 31).toUInt32
    let word := levels[k]![w]! &&& ~~~bit
    levels := levels.modify k (·.set! w word)
    if word != 0 then
      break
    i := w
  return { levels, cap }

/-- `BTreeSet::first`: the smallest position, if any. -/
def min? (s : PositionSet) : Option Nat := Id.run do
  let count := s.levels.size
  if s.levels[count - 1]![0]! == 0 then
    return none
  let mut i := 0
  for j in [0:count] do
    let word := s.levels[count - 1 - j]![i]!
    -- index of the lowest set bit
    i := i * 32 + ((word &&& (0 - word)).log2).toNat
  return some i

end PositionSet

-- ================================== Pivots ==================================================

/-- Rust `TreeData` (the solver data that the pivots read and change) together with Rust
`IncrementalPivots` (the pivot state that the Java algorithm does not keep). -/
structure Pivots where
  /-- Internal id of the source of each edge. -/
  eSrcId : Array Nat
  /-- Internal id of the target of each edge. -/
  eTgtId : Array Nat
  /-- `NEdge.delta` of each edge. -/
  eDelta : Array Int
  /-- Rust `incidence`: the edges of each node, incoming edges, then outgoing edges. -/
  nodeEdges : Array (Array Nat)
  /-- Tree edge flags (Java `NEdge.treeEdge`). -/
  eTree : Array Bool
  /-- Tree edges of each node, in incidence order. -/
  treeEdges : Array (Array Nat)
  /-- Tree edges in the insertion order of Java's `treeEdges` (rebuilt by `finish`). -/
  treeEdgeIds : Array Nat
  /-- Postorder number of each node. -/
  poId : Array Int
  /-- Lowest postorder number in the subtree of each node. -/
  lowestPoId : Array Int
  /-- Cut value of each tree edge. -/
  cutvalue : FloatArray
  /-- Layer of each node, without `layerOffset`. -/
  nLayer : Array Int
  /-- Tree edge from each node to its parent, `NO_EDGE` for the root (node 0). -/
  parentEdge : Array Nat := #[]
  /-- Node of each postorder number `1..=nodes`. -/
  poNode : Array Nat := #[]
  /-- Position of each tree edge in the insertion order of Java's `treeEdges`. -/
  position : Array Nat := #[]
  /-- Edge at each position. A position whose edge has left the tree is stale. -/
  positionEdge : Array Nat := #[]
  /-- Positions of the tree edges with a negative cut value. -/
  negative : PositionSet := {}
  /-- `cycleMark[node] == pivot` for the nodes on the cycle of the current pivot. -/
  cycleMark : Array Nat := #[]
  /-- Number of the current pivot (0 before the first one: every node counts as on the cycle). -/
  pivot : Nat := 0
  /-- Added to every layer by `finish`. -/
  layerOffset : Int := 0

namespace Pivots

/-- Rust `TreeData::head_interval`: `(low, high, isHead)` for a tree edge: the postorder numbers of
the subtree below the edge, and whether that subtree is the head component. A node is in the head
component iff `(low ≤ po ∧ po ≤ high) == isHead`. -/
@[inline] def headInterval (p : Pivots) (edge : Nat) : Int × Int × Bool :=
  let source := p.eSrcId[edge]!
  let target := p.eTgtId[edge]!
  let poSource := p.poId[source]!
  let poTarget := p.poId[target]!
  if poSource >= poTarget then
    (p.lowestPoId[target]!, poTarget, true)
  else
    (p.lowestPoId[source]!, poSource, false)

/-- Rust `TreeData::slack`: `target.layer - source.layer - edge.delta`. -/
@[inline] def slack (p : Pivots) (edge : Nat) : Int :=
  p.nLayer[p.eTgtId[edge]!]! - p.nLayer[p.eSrcId[edge]!]! - p.eDelta[edge]!

/-- Rust `smaller_component`: the postorder ranges `(first₁, last₁, first₂, last₂)` of the smaller
of the subtree `low..=high` and the rest of the tree, and whether that is the subtree. An empty
range has `first > last`. -/
@[inline] def smallerComponent (p : Pivots) (low high : Int) : Int × Int × Int × Int × Bool :=
  let nodes : Int := p.poId.size
  if (high - low + 1) * 2 <= nodes then
    (low, high, 1, 0, true)
  else
    (1, low - 1, high + 1, nodes, false)

/-- Rust `swap_tree_edge`: replaces the tree edge `leave` with `enter` in the tree adjacency of
their end nodes. The adjacency keeps the incidence order: incoming edges, then outgoing edges, each
by edge number (key `(isOutgoing, id)`, `false < true`). The postorder traversal follows it. -/
def swapTreeEdge (treeEdges : Array (Array Nat)) (eSrcId eTgtId : Array Nat) (leave enter : Nat) :
    Array (Array Nat) := Id.run do
  let mut treeEdges := treeEdges
  for node in #[eSrcId[leave]!, eTgtId[leave]!] do
    treeEdges := treeEdges.modify node (·.filter (· != leave))
  let source := eSrcId[enter]!
  for node in #[source, eTgtId[enter]!] do
    let keyOut := source == node
    let adj := treeEdges[node]!
    -- partition point of `(isOutgoing, id) < (keyOut, enter)`
    let mut lo := 0
    let mut hi := adj.size
    while lo < hi do
      let mid := (lo + hi) / 2
      let eid := adj[mid]!
      let out := eSrcId[eid]! == node
      if (!out && keyOut) || (out == keyOut && eid < enter) then lo := mid + 1 else hi := mid
    treeEdges := treeEdges.modify node (·.insertIdx! lo enter)
  return treeEdges

/-- Moves the nodes `moved[k:]` to the postorder numbers `po..stop`, shifting their numbers by
`shift` (the move loop of Rust `number`). Returns the next `k` and the arrays. -/
private def moveSubtree (moved : Array Nat) (k : Nat) (shift : Int) (po stop : Nat)
    (poId lowestPoId : Array Int) (poNode : Array Nat) : Nat × Array Int × Array Int × Array Nat :=
  if po < stop then
    let node := moved[k]!
    moveSubtree moved (k + 1) shift (po + 1) stop (poId.modify node (· + shift))
      (lowestPoId.modify node (· + shift)) (poNode.set! po node)
  else
    (k, poId, lowestPoId, poNode)
termination_by stop - po

/-- Rust `IncrementalPivots::number`: numbers the subtree of `start` (entered by `startParent`) in
postorder from `first`, as the solver's postorder traversal, and returns the next number.

During a pivot, only the nodes on the cycle are traversed. A child off the cycle has the same
subtree as before, so the numbers of the subtree move by the same amount. They are moved after the
traversal, because the traversal reads `poNode` at the old numbers. Before the first pivot every
node counts as on the cycle. -/
def number (p : Pivots) (start startParent : Nat) (first : Int) : Pivots × Int := Id.run do
  let mut poId := p.poId
  let mut lowestPoId := p.lowestPoId
  let mut parentEdge := p.parentEdge
  let mut poNode := p.poNode
  let p := { p with poId := #[], lowestPoId := #[], parentEdge := #[], poNode := #[] }
  let mut next := first
  -- stack frames `(node, parent edge, adjacency cursor, lowest)`
  let mut stNode : Array Nat := #[start]
  let mut stParent : Array Nat := #[startParent]
  let mut stCursor : Array Nat := #[0]
  let mut stLowest : Array Int := #[I32_MAX]
  -- subtrees off the cycle that move: `(old first, new first, size)`
  let mut moveOld : Array Int := #[]
  let mut moveNew : Array Int := #[]
  let mut moveSize : Array Int := #[]
  -- nodes on the cycle with their new numbers
  let mut numNode : Array Nat := #[]
  let mut numPo : Array Int := #[]
  while !stNode.isEmpty do
    let top := stNode.size - 1
    let node := stNode[top]!
    let parent := stParent[top]!
    let adj := p.treeEdges[node]!
    let mut cursor := stCursor[top]!
    let mut lowest := stLowest[top]!
    let mut child := NO_EDGE
    let mut childEdge := NO_EDGE
    while cursor < adj.size do
      let edge := adj[cursor]!
      cursor := cursor + 1
      if edge == parent then
        continue
      let source := p.eSrcId[edge]!
      let opposite := if source == node then p.eTgtId[edge]! else source
      if p.cycleMark[opposite]! != p.pivot then
        let oldFirst := lowestPoId[opposite]!
        let size := poId[opposite]! - oldFirst + 1
        if oldFirst != next then
          moveOld := moveOld.push oldFirst
          moveNew := moveNew.push next
          moveSize := moveSize.push size
        lowest := min lowest next
        next := next + size
        continue
      child := opposite
      childEdge := edge
      break
    if child != NO_EDGE then
      stCursor := stCursor.set! top cursor
      stLowest := stLowest.set! top lowest
      stNode := stNode.push child
      stParent := stParent.push childEdge
      stCursor := stCursor.push 0
      stLowest := stLowest.push I32_MAX
    else
      stNode := stNode.pop
      stParent := stParent.pop
      stCursor := stCursor.pop
      stLowest := stLowest.pop
      let low := min lowest next
      poId := poId.set! node next
      lowestPoId := lowestPoId.set! node low
      parentEdge := parentEdge.set! node parent
      numNode := numNode.push node
      numPo := numPo.push next
      next := next + 1
      if top > 0 then
        stLowest := stLowest.modify (top - 1) (min · low)
  -- read the moved nodes at their old numbers before writing any new number
  let mut moved : Array Nat := #[]
  for i in [0:moveOld.size] do
    let oldFirst := moveOld[i]!.toNat
    moved := moved ++ poNode.extract oldFirst (oldFirst + moveSize[i]!.toNat)
  let mut k := 0
  for i in [0:moveOld.size] do
    let newFirst := moveNew[i]!.toNat
    (k, poId, lowestPoId, poNode) := moveSubtree moved k (moveNew[i]! - moveOld[i]!) newFirst
      (newFirst + moveSize[i]!.toNat) poId lowestPoId poNode
  for i in [0:numNode.size] do
    poNode := poNode.set! numPo[i]!.toNat numNode[i]!
  return ({ p with poId, lowestPoId, parentEdge, poNode }, next)

/-- Rust `IncrementalPivots::new`: numbers the tree as the solver does (also recording the parent
edges) and records the positions of the tree edges. The tree must span every node. -/
def start (p : Pivots) : Pivots := Id.run do
  let nodes := p.poId.size
  let treeEdgeIds := p.treeEdgeIds
  let p := { p with
    parentEdge := Array.replicate nodes NO_EDGE
    poNode := Array.replicate (nodes + 1) 0
    position := Array.replicate p.eTree.size 0
    positionEdge := Array.mkEmpty (treeEdgeIds.size * 2)
    negative := PositionSet.empty (treeEdgeIds.size * 2)
    cycleMark := Array.replicate nodes 0
    pivot := 0
    layerOffset := 0 }
  -- the same traversal as the solver's, which also records the parent edges
  let (p, _) := number p 0 NO_EDGE 1
  let mut position := p.position
  let mut positionEdge := p.positionEdge
  let mut negative := p.negative
  let p := { p with position := #[], positionEdge := #[], negative := {} }
  for edge in treeEdgeIds do
    let pos := positionEdge.size
    position := position.set! edge pos
    positionEdge := positionEdge.push edge
    if p.cutvalue[edge]! < FUZZY_ST_ZERO then
      negative := negative.insert pos
  return { p with position, positionEdge, negative }

/-- Java `leaveEdge`: the first tree edge with a negative cut value. -/
def leaveEdge (p : Pivots) : Option Nat :=
  p.negative.min?.map fun pos => p.positionEdge[pos]!

/-- Loop of `enterEdge`: scans the edges `adj[i:]` of the node of postorder number `po`, then the
nodes of the numbers up to `last`, and keeps the edge from the head component to the other one with
the least slack, the first in edge order on ties. Returns `(best, bestSlack)`. -/
private partial def enterScan (p : Pivots) (low high : Int) (isHead : Bool) (last po : Int)
    (adj : Array Nat) (i : Nat) (best : Nat) (bestSlack : Int) : Nat × Int :=
  if i < adj.size then
    let edge := adj[i]!
    let poSource := p.poId[p.eSrcId[edge]!]!
    let poTarget := p.poId[p.eTgtId[edge]!]!
    if ((low <= poSource && poSource <= high) == isHead)
        && ((low <= poTarget && poTarget <= high) != isHead) then
      let slack := slack p edge
      -- Java keeps the first edge of the least slack, and an edge of slack
      -- `Integer.MAX_VALUE` never.
      if slack < bestSlack || (slack == bestSlack && best != NO_EDGE && edge < best) then
        enterScan p low high isHead last po adj (i + 1) edge slack
      else
        enterScan p low high isHead last po adj (i + 1) best bestSlack
    else
      enterScan p low high isHead last po adj (i + 1) best bestSlack
  else if po < last then
    let po := po + 1
    enterScan p low high isHead last po p.nodeEdges[p.poNode[po.toNat]!]! 0 best bestSlack
  else
    (best, bestSlack)

/-- Java `enterEdge`: of the edges from the head component to the other one, the one with the
least slack, and of those the first in edge order. -/
def enterEdge (p : Pivots) (leave : Nat) : Option Nat :=
  let (low, high, isHead) := headInterval p leave
  let (first₁, last₁, first₂, last₂, _) := smallerComponent p low high
  -- Every edge between the components has exactly one end node in the smaller one.
  let scan (first last : Int) (best : Nat) (bestSlack : Int) : Nat × Int :=
    if first <= last then
      enterScan p low high isHead last first p.nodeEdges[p.poNode[first.toNat]!]! 0 best bestSlack
    else
      (best, bestSlack)
  let (best, bestSlack) := scan first₁ last₁ NO_EDGE I32_MAX
  let (best, _) := scan first₂ last₂ best bestSlack
  if best == NO_EDGE then none else some best

/-- Rust `set_cutvalue` (the `negative` part): keeps `negative` up to date when the cut value at
`position` changes from `old` to `value`. -/
@[inline] private def updateNegative (negative : PositionSet) (position : Nat) (old value : Float) :
    PositionSet :=
  let wasNegative := old < FUZZY_ST_ZERO
  let isNegative := value < FUZZY_ST_ZERO
  if wasNegative == isNegative then negative
  else if isNegative then negative.insert position
  else negative.erase position

/-- Java `exchange`: makes `enter` a tree edge in place of `leave`. The arrays that a pivot
changes are moved out of `p` first, so they are updated in place. -/
def exchange (p : Pivots) (leave enter : Nat) : Pivots := Id.run do
  let pivot := p.pivot + 1
  let mut cycleMark := p.cycleMark
  let mut cutvalue := p.cutvalue
  let mut negative := p.negative
  let mut eTree := p.eTree
  let mut position := p.position
  let mut positionEdge := p.positionEdge
  let mut treeEdges := p.treeEdges
  let mut nLayer := p.nLayer
  let p := { p with
    pivot, cycleMark := #[], cutvalue := ⟨#[]⟩, negative := {}, eTree := #[], position := #[]
    positionEdge := #[], treeEdges := #[], nLayer := #[] }
  let cut := cutvalue[leave]!
  let enterSource := p.eSrcId[enter]!
  let enterTarget := p.eTgtId[enter]!
  let poEnterSource := p.poId[enterSource]!
  let poEnterTarget := p.poId[enterTarget]!

  -- The cut values of the other tree edges on the cycle of `enter` change by the cut value of
  -- `leave`. Walk up from both end nodes of `enter` to the top node of the cycle, the first node
  -- whose subtree has both.
  let mut top := enterSource
  for (start, other) in [(enterSource, poEnterTarget), (enterTarget, poEnterSource)] do
    let mut node := start
    while true do
      cycleMark := cycleMark.set! node pivot
      if p.lowestPoId[node]! <= other && other <= p.poId[node]! then
        break
      let edge := p.parentEdge[node]!
      if edge != leave then
        -- the target of `enter` is in the head component of `edge`: the cut value grows by the
        -- cut value of `leave`
        let (low, high, isHead) := headInterval p edge
        -- `old` is read before the update, which keeps `cutvalue` unique
        let old := cutvalue[edge]!
        let value := if (low <= poEnterTarget && poEnterTarget <= high) == isHead then old + cut
          else old - cut
        cutvalue := cutvalue.set! edge value
        negative := updateNegative negative position[edge]! old value
      node := if p.eSrcId[edge]! == node then p.eTgtId[edge]! else p.eSrcId[edge]!
    top := node

  -- Java removes `leave` from `treeEdges` and adds `enter` at the end.
  negative := negative.erase position[leave]!
  eTree := (eTree.set! leave false).set! enter true
  let pos := positionEdge.size
  position := position.set! enter pos
  positionEdge := positionEdge.push enter
  cutvalue := cutvalue.set! enter (-cut)
  if -cut < FUZZY_ST_ZERO then
    negative := negative.insert pos
  treeEdges := swapTreeEdge treeEdges p.eSrcId p.eTgtId leave enter

  -- Java adds `delta` to the layer of every node outside the head component. The postorder
  -- numbers are still those of the old tree here.
  let (low, high, isHead) := headInterval p leave
  let mut delta := nLayer[enterTarget]! - nLayer[enterSource]! - p.eDelta[enter]!
  if (low <= poEnterTarget && poEnterTarget <= high) != isHead then
    delta := -delta
  let (first₁, last₁, first₂, last₂, smallerIsSubtree) := smallerComponent p low high
  let smallerIsHead := smallerIsSubtree == isHead
  let shift := if smallerIsHead then -delta else delta
  for (first, last) in [(first₁, last₁), (first₂, last₂)] do
    let mut po := first
    while po <= last do
      nLayer := nLayer.modify p.poNode[po.toNat]! (· + shift)
      po := po + 1
  let layerOffset := if smallerIsHead then p.layerOffset + delta else p.layerOffset
  let p := { p with
    cycleMark, cutvalue, negative, eTree, position, positionEdge, treeEdges, nLayer, layerOffset }

  -- The subtree of the top node has the same nodes in the new tree, so it takes the same
  -- postorder numbers.
  let parent := p.parentEdge[top]!
  let first := p.lowestPoId[top]!
  return (number p top parent first).1

/-- Rust `IncrementalPivots::finish`: adds the layer offset and puts the tree edges back in Java's
order. -/
def finish (p : Pivots) : Pivots := Id.run do
  let mut nLayer := p.nLayer
  let p := { p with nLayer := #[] }
  let offset : Int := p.layerOffset
  if offset != 0 then
    nLayer := nLayer.map (· + offset)
  let mut treeEdgeIds : Array Nat := Array.mkEmpty p.treeEdgeIds.size
  for pos in [0:p.positionEdge.size] do
    let edge := p.positionEdge[pos]!
    if p.eTree[edge]! && p.position[edge]! == pos then
      treeEdgeIds := treeEdgeIds.push edge
  return { p with nLayer, treeEdgeIds }

/-- Rust `IncrementalPivots::java_layer` (tests): the layer of `node` as Java has it. -/
def javaLayer (p : Pivots) (node : Nat) : Int :=
  p.nLayer[node]! + p.layerOffset

/-- Rust `IncrementalPivots::java_tree_edge_order` (tests): the tree edges in Java's order. -/
def javaTreeEdgeOrder (p : Pivots) : Array Nat := Id.run do
  let mut edges := #[]
  for pos in [0:p.positionEdge.size] do
    let edge := p.positionEdge[pos]!
    if p.eTree[edge]! && p.position[edge]! == pos then
      edges := edges.push edge
  return edges

/-- Rust `IncrementalPivots::run`: makes pivots until no tree edge has a negative cut value, or
until `iterationLimit` pivots, as the loop in Java `NetworkSimplex.execute`. The tree must span
every node, and every cut value must be an exact integer. -/
def run (p : Pivots) (iterationLimit : Int) : Pivots := Id.run do
  -- An optimal tree needs no pivot and none of the state below.
  if iterationLimit <= 0 || !p.treeEdgeIds.any (fun edge => p.cutvalue[edge]! < FUZZY_ST_ZERO) then
    return p
  let mut p := start p
  let mut iteration : Int := 0
  while true do
    let some leave := leaveEdge p | break
    if iteration >= iterationLimit then
      break
    -- Rust prints a diagnostic under `ELK_TRACE_NETWORK_SIMPLEX` when no entering edge exists
    -- (not ported, as in `NetworkSimplex.executeWithMonitor`)
    let some enter := enterEdge p leave | break
    p := exchange p leave enter
    iteration := iteration + 1
  return finish p

end Pivots

end Elk.Alg.Common.NetworkSimplex
