import Elk.Graph
import Elk.Core.Util.Java
import Elk.Alg.Force.Graph.FGraph
import Elk.Alg.Force.Options.StressOptions
import Elk.Alg.Force.Stress.Dimension
import Elk.Core.Util.FloatConst
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.force.stress.StressMajorization`

Port of `stress_majorization.rs` (elk-rs): stress majorization after Gansner, Koren and North.

`init` computes the all-pairs shortest path matrix `apsp` (Dijkstra from every node over the
undirected edge graph, edge length `DESIRED_EDGE_LENGTH` of the edge or of the graph) and the weights
`w[i][j] = 1 / apsp[i][j]^2` (`∞` where the distance is 0, as in Java). Both are indexed by the arena `nodeId`s.

`execute` iterates: every non-`FIXED` node in node list order is moved to the weighted average of the
positions suggested by all other nodes (Gauss-Seidel: later nodes already see the new positions of
earlier ones; `DIMENSION` restricts the update to x or y), until the relative stress decrease drops
below `EPSILON`, the previous stress is 0 or `ITERATION_LIMIT` is reached.

The Rust Dijkstra uses `std::collections::BinaryHeap` ordered by (cost ascending, position descending);
the heap below pops entries in exactly that order, so ties between equally distant nodes are
processed in the same sequence. The `ElkTrace.stress` diagnostics of Rust (stderr only) are not ported.
-/

namespace Elk.Alg.Force.Stress

open Elk.Graph Elk.Core.Util Elk.Alg.Force.Graph Elk.Alg.Force.Options

/-! The Dijkstra priority queue (elk-rs `BinaryHeap<State>`) is a binary heap stored in parallel
unboxed arrays `heapCost : FloatArray` and `heapPos : Array Nat` with an explicit entry count
`cnt`: entry `i < cnt` is `(heapCost[i], heapPos[i])` = (cost, position), slots past `cnt` are
stale and reused across all `n` sources. Only the source `(0.0, source)` is pushed initially:
Java also queues every other node with distance `Integer.MAX_VALUE`, but for edge lengths that are
not negative those entries pop only after all reachable nodes and can never satisfy
`MAX_VALUE + edgeLen < dist[v]`, so omitting them gives the same distance matrix (with a negative
edge length `javaDijkstra` runs Java's queue literally). -/

/-- `State::cmp(a, b) == Greater`: `(ac, ap)` is popped before `(bc, bp)` (lower cost first; on a tie
the higher position first). `Float.comparePartial bc ac` spelled out: `.lt` → false, `.gt` → true,
otherwise (equal or NaN) the positions decide. -/
@[inline] private def popsBefore (ac : Float) (ap : Nat) (bc : Float) (bp : Nat) : Bool :=
  if bc < ac then false else if bc > ac then true else ap > bp

/-- Mutable buffers reused across the `n` Dijkstra runs of `StressMajorization.init`. -/
private structure DijkstraBufs where
  heapCost : FloatArray
  heapPos : Array Nat
  visited : Array Nat
  deriving Inhabited

/-- Restores the heap property upwards from `i` (tail recursive, in place). -/
private partial def siftUp (hc : FloatArray) (hp : Array Nat) (i : Nat) (zero : Float) :
    FloatArray × Array Nat :=
  if i == 0 then (hc, hp)
  else
    let p := (i - 1) >>> 1
    let ci := fgetU hc i.toUSize zero
    let cp := fgetU hc p.toUSize zero
    let pi := hp[i]!
    let pp := hp[p]!
    if popsBefore ci pi cp pp then
      siftUp (fsetU (fsetU hc i.toUSize cp) p.toUSize ci) ((hp.set! i pp).set! p pi) p zero
    else (hc, hp)

/-- Restores the heap property downwards from `i` in a heap of `n` entries. -/
private partial def siftDown (hc : FloatArray) (hp : Array Nat) (n i : Nat) (zero : Float) :
    FloatArray × Array Nat :=
  let l := 2 * i + 1
  if l >= n then (hc, hp)
  else
    let r := l + 1
    let ci := fgetU hc i.toUSize zero
    let pi := hp[i]!
    let cl := fgetU hc l.toUSize zero
    let pl := hp[l]!
    let (best, cb, pb) := if popsBefore cl pl ci pi then (l, cl, pl) else (i, ci, pi)
    let (best, cb, pb) :=
      if r < n then
        let cr := fgetU hc r.toUSize zero
        let pr := hp[r]!
        if popsBefore cr pr cb pb then (r, cr, pr) else (best, cb, pb)
      else (best, cb, pb)
    if best == i then (hc, hp)
    else
      siftDown (fsetU (fsetU hc i.toUSize cb) best.toUSize ci) ((hp.set! i pb).set! best pi) n best zero

/-- Pushes `(cost, pos)` onto a heap of `cnt` entries (which then has `cnt + 1`). -/
@[inline] private def heapPush (hc : FloatArray) (hp : Array Nat) (cnt : Nat) (cost : Float) (pos : Nat)
    (zero : Float) : FloatArray × Array Nat :=
  let hc := if cnt < hc.size then fsetU hc cnt.toUSize cost else hc.push cost
  let hp := if cnt < hp.size then hp.set! cnt pos else hp.push pos
  siftUp hc hp cnt zero

/-- Removes the top entry (entry 0) of a heap of `cnt > 0` entries (which then has `cnt - 1`). -/
private def heapRemoveTop (hc : FloatArray) (hp : Array Nat) (cnt : Nat) (zero : Float) :
    FloatArray × Array Nat :=
  let rest := cnt - 1
  if rest == 0 then (hc, hp)
  else
    let lastCost := fgetU hc rest.toUSize zero
    let lastPos := hp[rest]!
    siftDown (fsetU hc 0 lastCost) (hp.set! 0 lastPos) rest 0 zero

/-- Flat CSR representation of the undirected weighted graph for Dijkstra. -/
private structure CsrAdj where
  off : Array Nat
  nbr : Array Nat
  len : FloatArray
  deriving Inhabited

/-- State of the relaxation loop: distances, heap arrays and heap entry count. -/
private structure RelaxState where
  dist : FloatArray
  hc : FloatArray
  hp : Array Nat
  cnt : Nat
  deriving Inhabited

/-- Relaxes the edges `k, k + 1, …, hi - 1` leaving `position` (`dPos = dist[position]`). -/
private partial def relax (nbr : Array Nat) (elen : FloatArray) (visited : Array Nat) (stamp : Nat)
    (dPos zero : Float) (k hi : Nat) (dist hc : FloatArray) (hp : Array Nat) (cnt : Nat) : RelaxState :=
  if k < hi then
    let otherId := nbr[k]!
    if visited[otherId]! == stamp then
      relax nbr elen visited stamp dPos zero (k + 1) hi dist hc hp cnt
    else
      let next := dPos + fgetU elen k.toUSize zero
      if next < fgetU dist otherId.toUSize zero then
        let (hc, hp) := heapPush hc hp cnt next otherId zero
        relax nbr elen visited stamp dPos zero (k + 1) hi (fsetU dist otherId.toUSize next) hc hp (cnt + 1)
      else
        relax nbr elen visited stamp dPos zero (k + 1) hi dist hc hp cnt
  else ⟨dist, hc, hp, cnt⟩

/-- Fills a `FloatArray` with `n` copies of `v` without allocating a boxed `Array Float`. -/
private partial def fillFloatArray (n : Nat) (v : Float) (i : Nat) (a : FloatArray) : FloatArray :=
  if i < n then fillFloatArray n v (i + 1) (a.push v) else a

/-- Main loop of `dijkstra`, tail recursive so `dist`, `visited` and the heap stay unshared. -/
private partial def dijkstraLoop (adj : CsrAdj) (stamp : Nat) (zero : Float) (dist hc : FloatArray)
    (hp visited : Array Nat) (cnt : Nat) : FloatArray × DijkstraBufs :=
  if cnt == 0 then (dist, ⟨hc, hp, visited⟩)
  else
    let cost := fgetU hc 0 zero
    let position := hp[0]!
    let (hc, hp) := heapRemoveTop hc hp cnt zero
    let cnt := cnt - 1
    if visited[position]! == stamp then
      dijkstraLoop adj stamp zero dist hc hp visited cnt
    else
      let visited := visited.set! position stamp
      let dPos := fgetU dist position.toUSize zero
      if cost > dPos then
        dijkstraLoop adj stamp zero dist hc hp visited cnt
      else
        let lo := adj.off[position]!
        let hi := adj.off[position + 1]!
        let ⟨dist, hc, hp, cnt⟩ := relax adj.nbr adj.len visited stamp dPos zero lo hi dist hc hp cnt
        dijkstraLoop adj stamp zero dist hc hp visited cnt

/-- Java's initial distance of every node but the source: `dist[n.id] = Integer.MAX_VALUE`
(`StressMajorization.dijkstra`), so a node that is not reachable keeps the finite distance
`2147483647` (not `∞`). -/
private def unreachableDistance : Float := 2147483647.0

/-- `dijkstra_flat`: shortest path distances from `source` over the flat CSR adjacency lists. -/
private def dijkstra (adj : CsrAdj) (n source : Nat) (bufs : DijkstraBufs) : FloatArray × DijkstraBufs :=
  let zero : Float := fl0p0
  let dist := fsetU (fillFloatArray n unreachableDistance 0 (FloatArray.emptyWithCapacity n)) source.toUSize zero
  match bufs with
  | ⟨hc, hp, visited⟩ =>
    let (hc, hp) := heapPush hc hp 0 zero source zero
    dijkstraLoop adj (source + 1) zero dist hc hp visited 1

/-- Java `PriorityQueue.siftUp(k, x)` with the comparator `Double.compare(dist[a], dist[b])` on the
live `dist` (`x` sits at slot `k` of `q`, which holds `k + 1` or more entries). -/
private def jSiftUp (dist : FloatArray) (q : Array Nat) (k0 x : Nat) : Array Nat := Id.run do
  let mut q := q
  let mut k := k0
  let dx := dist.get! x
  while k > 0 do
    let parent := (k - 1) >>> 1
    let e := q[parent]!
    if Float.compareJava dx (dist.get! e) != .lt then break
    q := q.set! k e
    k := parent
  return q.set! k x

/-- Java `PriorityQueue.siftDown(k, x)` in a queue of `n` entries (`n = q.size`). -/
private def jSiftDown (dist : FloatArray) (q : Array Nat) (k0 x n : Nat) : Array Nat := Id.run do
  let mut q := q
  let mut k := k0
  let half := n >>> 1
  let dx := dist.get! x
  while k < half do
    let mut child := 2 * k + 1
    let mut c := q[child]!
    let right := child + 1
    if right < n && Float.compareJava (dist.get! c) (dist.get! q[right]!) == .gt then
      child := right
      c := q[child]!
    if Float.compareJava dx (dist.get! c) != .gt then break
    q := q.set! k c
    k := child
  return q.set! k x

/-- Java `PriorityQueue.add(x)`. -/
private def jAdd (dist : FloatArray) (q : Array Nat) (x : Nat) : Array Nat :=
  jSiftUp dist (q.push x) q.size x

/-- Java `PriorityQueue.poll()` of a non-empty queue: the least entry and the remaining queue. -/
private def jPoll (dist : FloatArray) (q : Array Nat) : Nat × Array Nat :=
  let result := q[0]!
  let x := q.back!
  let q := q.pop
  if q.isEmpty then (result, q) else (result, jSiftDown dist q 0 x q.size)

/-- Java `PriorityQueue.remove(o)` (`indexOf`, then `removeAt`): a missing element is ignored. -/
private def jRemove (dist : FloatArray) (q : Array Nat) (o : Nat) : Array Nat :=
  match q.findIdx? (· == o) with
  | none => q
  | some i =>
    let s := q.size - 1
    if s == i then q.pop
    else
      let moved := q[s]!
      let q := q.pop
      let q := jSiftDown dist q i moved s
      if q[i]! == moved then jSiftUp dist q i moved else q

/-- `StressMajorization.dijkstra(source, dist)` ported literally, with Java's `PriorityQueue`
(comparator on the live distances, all nodes queued in node list order `order`, `remove(v)` then
`add(v)` on every improvement) and `Integer.MAX_VALUE` as the initial distance. Used when some edge
length is negative: then the poll order of equally distant nodes and of the unreachable nodes
(which relax their neighbors with `MAX_VALUE + length`) changes the result, so the heap of
`dijkstra` (which only orders by cost and position) cannot be used. -/
private def javaDijkstra (adj : CsrAdj) (n source : Nat) (order : Array Nat) : FloatArray := Id.run do
  let mut dist := fillFloatArray n unreachableDistance 0 (FloatArray.emptyWithCapacity n)
  dist := dist.set! source fl0p0
  let mut q : Array Nat := Array.mkEmpty n
  for id in order do
    q := jAdd dist q id
  let mut mark : Array Bool := Array.replicate n false
  while !q.isEmpty do
    let (u, q') := jPoll dist q
    q := q'
    mark := mark.set! u true
    for k in [adj.off[u]!:adj.off[u + 1]!] do
      let v := adj.nbr[k]!
      if mark[v]! then continue
      let d := dist.get! u + adj.len.get! k
      if d < dist.get! v then
        dist := dist.set! v d
        q := jRemove dist q v
        q := jAdd dist q v
  return dist

/-- Builds a flat CSR adjacency list preserving each node's edge insertion order. -/
private def buildCsr (graph : FGraph) (n : Nat) (desiredEdgeLength : Float) : CsrAdj := Id.run do
  let mut deg : Array Nat := Array.replicate n 0
  let mut srcIds : Array Nat := Array.mkEmpty graph.edges.size
  let mut tgtIds : Array Nat := Array.mkEmpty graph.edges.size
  let mut lens : FloatArray := FloatArray.emptyWithCapacity graph.edges.size
  for eid in graph.edges do
    let sourceId := (graph.arena.edgeSource[eid.idx]!).map fun nid => graph.arena.nodeId[nid.idx]!
    let targetId := (graph.arena.edgeTarget[eid.idx]!).map fun nid => graph.arena.nodeId[nid.idx]!
    if let (some sid, some tid) := (sourceId, targetId) then
      let edgeProps := graph.arena.edgeProperties[eid.idx]!
      let edgeLen :=
        if edgeProps.has StressOptions.DESIRED_EDGE_LENGTH then
          edgeProps.getD StressOptions.DESIRED_EDGE_LENGTH desiredEdgeLength
        else desiredEdgeLength
      if sid < n then deg := deg.set! sid (deg[sid]! + 1)
      if tid < n then deg := deg.set! tid (deg[tid]! + 1)
      srcIds := srcIds.push sid
      tgtIds := tgtIds.push tid
      lens := lens.push edgeLen
  let mut off : Array Nat := Array.mkEmpty (n + 1)
  let mut total := 0
  for i in [0:n] do
    off := off.push total
    total := total + deg[i]!
  off := off.push total
  let mut cur := off
  let mut nbr : Array Nat := Array.replicate total 0
  let mut elen := fillFloatArray total fl0p0 0 (FloatArray.emptyWithCapacity total)
  for i in [0:srcIds.size] do
    let sid := srcIds[i]!
    let tid := tgtIds[i]!
    let l := fgetU lens i.toUSize fl0p0
    if sid < n then
      let p := cur[sid]!
      nbr := nbr.set! p tid
      elen := fsetU elen p.toUSize l
      cur := cur.set! sid (p + 1)
    if tid < n then
      let p := cur[tid]!
      nbr := nbr.set! p sid
      elen := fsetU elen p.toUSize l
      cur := cur.set! tid (p + 1)
  return ⟨off, nbr, elen⟩

/-- Computes the weight row `w[j] = 1 / (d[j] * d[j])` from a distance row, unguarded like Java's
`initialize` (`1.0 / (dij * dij)`: a distance 0, as of the diagonal or of a zero edge length, gives
`∞`; the diagonal is never read). -/
private partial def weightsRow (d : FloatArray) (one : Float) (j : USize) (row : FloatArray) : FloatArray :=
  if h : j < d.usize then
    let dij := d.uget j (FloatArray.usize_lt_size h)
    weightsRow d one (j + 1) (row.push (one / (dij * dij)))
  else row

/-- elk-rs `StressMajorization`: the matrices and options computed by `initialize`. -/
structure StressMajorization where
  apsp : Array FloatArray := #[]
  w : Array FloatArray := #[]
  desiredEdgeLength : Float := fl0p0
  dim : Dimension := .xy
  epsilon : Float := fl0p0
  iterationLimit : Int := 0

namespace StressMajorization

/-- `StressMajorization::initialize(graph)` (named `init`, `initialize` is a Lean keyword): options, all-pairs shortest paths and weights (a graph
with at most one node leaves the default instance). -/
def init (graph : FGraph) : StressMajorization := Id.run do
  let n := graph.nodes.size
  if n <= 1 then return {}
  let dim := graph.props.getD StressOptions.DIMENSION Dimension.xy
  let iterationLimit := graph.props.getD StressOptions.ITERATION_LIMIT 2147483647
  let epsilon := graph.props.getD StressOptions.EPSILON fl0p001
  let desiredEdgeLength := graph.props.getD StressOptions.DESIRED_EDGE_LENGTH fl100p0
  let adj := buildCsr graph n desiredEdgeLength
  let mut bufs : DijkstraBufs :=
    ⟨FloatArray.emptyWithCapacity (2 * n), Array.emptyWithCapacity (2 * n), Array.replicate n 0⟩
  let mut apsp : Array FloatArray := Array.mkEmpty n
  let mut w : Array FloatArray := Array.mkEmpty n
  -- Java's queue order and negative lengths (see `javaDijkstra`)
  let order := graph.nodes.map fun nid => graph.arena.nodeId[nid.idx]!
  let mut hasNegative := false
  for i in [0:adj.len.size] do
    if adj.len.get! i < fl0p0 then hasNegative := true
  for sourceId in [0:n] do
    let mut dist : FloatArray := FloatArray.emptyWithCapacity 0
    if hasNegative then
      dist := javaDijkstra adj n sourceId order
    else
      let (d, bufs') := dijkstra adj n sourceId bufs
      dist := d
      bufs := bufs'
    w := w.push (weightsRow dist fl1p0 0 (FloatArray.emptyWithCapacity n))
    apsp := apsp.push dist
  return { apsp, w, desiredEdgeLength, dim, epsilon, iterationLimit }

/-- `done(count, prev_stress, cur_stress)`. -/
def done (m : StressMajorization) (count : Int) (prevStress curStress : Float) : Bool :=
  prevStress == fl0p0 || ((prevStress - curStress) / prevStress) < m.epsilon || count >= m.iterationLimit

/-- Whether `nodeIds` is the identity permutation `0, 1, …, n - 1`. -/
private partial def isIdentity (nodeIds : Array Nat) (i : Nat) : Bool :=
  if h : i < nodeIds.size then nodeIds[i] == i && isIdentity nodeIds (i + 1) else true

/-- The distance and weight matrices in node list order (one `FloatArray` per row of size `n`);
reuses `m.apsp` and `m.w` directly when `nodeIds` is already `0, 1, …, n - 1`. -/
private def permutedRows (m : StressMajorization) (nodeIds : Array Nat) (n : Nat) :
    Array FloatArray × Array FloatArray :=
  if isIdentity nodeIds 0 && m.apsp.size == n && m.w.size == n then (m.apsp, m.w)
  else Id.run do
    let mut a : Array FloatArray := Array.mkEmpty n
    let mut w : Array FloatArray := Array.mkEmpty n
    for i in [0:n] do
      let ui := nodeIds[i]!
      let aSrc := m.apsp[ui]!
      let wSrc := m.w[ui]!
      let mut aRow := FloatArray.emptyWithCapacity n
      let mut wRow := FloatArray.emptyWithCapacity n
      for j in [0:n] do
        let uj := nodeIds[j]!
        aRow := aRow.push (aSrc.get! uj)
        wRow := wRow.push (wSrc.get! uj)
      a := a.push aRow
      w := w.push wRow
    return (a, w)

/-- Unchecked inner loop of `computeStress` over `j = j0, …, posX.usize - 1` for one row
(`aRow.size = wRow.size = posY.size = posX.size`). -/
private partial def stressRowU (aRow wRow posX posY : FloatArray) (ha : aRow.size = posX.size)
    (hw : wRow.size = posX.size) (hy : posY.size = posX.size) (xi yi : Float) (j : USize)
    (stress : Float) : Float :=
  if h : j < posX.usize then
    have hx : j.toNat < posX.size := FloatArray.usize_lt_size h
    let dx := xi - posX.uget j hx
    let dy := yi - posY.uget j (by omega)
    let eucDist := Float.sqrt (dx * dx + dy * dy)
    let eucDisplacement := eucDist - aRow.uget j (by omega)
    stressRowU aRow wRow posX posY ha hw hy xi yi (j + 1)
      (stress + wRow.uget j (by omega) * eucDisplacement * eucDisplacement)
  else stress

/-- Checked fallback of `stressRowU` (when row sizes do not match `n`). -/
private partial def stressRowChecked (aRow wRow posX posY : FloatArray) (n : USize) (xi yi zero : Float)
    (j : USize) (stress : Float) : Float :=
  if j >= n then stress
  else
    let dx := xi - fgetU posX j zero
    let dy := yi - fgetU posY j zero
    let eucDist := Float.sqrt (dx * dx + dy * dy)
    let eucDisplacement := eucDist - fgetU aRow j zero
    stressRowChecked aRow wRow posX posY n xi yi zero (j + 1)
      (stress + fgetU wRow j zero * eucDisplacement * eucDisplacement)

/-- The rows `i, i + 1, …, n - 1` of `compute_stress_soa`. -/
private partial def stressRows (a w : Array FloatArray) (posX posY : FloatArray) (n : USize) (zero : Float)
    (i : USize) (stress : Float) : Float :=
  if i >= n then stress
  else
    let aRow := a[i.toNat]!
    let wRow := w[i.toNat]!
    let xi := fgetU posX i zero
    let yi := fgetU posY i zero
    let stress :=
      if h : aRow.size = posX.size ∧ wRow.size = posX.size ∧ posY.size = posX.size ∧ posX.usize = n then
        stressRowU aRow wRow posX posY h.1 h.2.1 h.2.2.1 xi yi (i + 1) stress
      else
        stressRowChecked aRow wRow posX posY n xi yi zero (i + 1) stress
    stressRows a w posX posY n zero (i + 1) stress

/-- `compute_stress_soa`: the stress `sum w[i][j] * (|p_i - p_j| - apsp[i][j])^2` over all pairs
`i < j` (matrices in node list order, see `permutedRows`). -/
def computeStress (a w : Array FloatArray) (posX posY : FloatArray) (n : Nat) : Float :=
  stressRows a w posX posY n.toUSize fl0p0 0 fl0p0

/-- The three sums of `compute_new_position_soa`; the float fields are stored unboxed. -/
private structure PositionSums where
  weightSum : Float
  xDisp : Float
  yDisp : Float
  deriving Inhabited

/-- Unchecked inner loop of `compute_new_position_soa` for `Dimension.xy` over `j ∈ [j0, limit)`,
where `limit ≤ posX.usize` (called for `[0, nodeIdx)` and `[nodeIdx + 1, n)` so `j == nodeIdx` is
never tested inside the loop). Preserves the exact floating-point operation order. -/
private partial def newPositionSumsXYU (aRow wRow posX posY : FloatArray) (ha : aRow.size = posX.size)
    (hw : wRow.size = posX.size) (hy : posY.size = posX.size) (limit : USize) (hlim : limit ≤ posX.usize)
    (ux uy zero : Float) (j : USize) (weightSum xDisp yDisp : Float) : PositionSums :=
  if h : j < limit then
    have h1 : j < posX.usize := Nat.lt_of_lt_of_le h hlim
    have hx : j.toNat < posX.size := FloatArray.usize_lt_size h1
    let vx := posX.uget j hx
    let vy := posY.uget j (by omega)
    let wij := wRow.uget j (by omega)
    let weightSum := weightSum + wij
    let dx := ux - vx
    let dy := uy - vy
    let eucDist := Float.sqrt (dx * dx + dy * dy)
    if eucDist > zero then
      let d := aRow.uget j (by omega)
      newPositionSumsXYU aRow wRow posX posY ha hw hy limit hlim ux uy zero (j + 1) weightSum
        (xDisp + wij * (vx + d * dx / eucDist)) (yDisp + wij * (vy + d * dy / eucDist))
    else
      newPositionSumsXYU aRow wRow posX posY ha hw hy limit hlim ux uy zero (j + 1) weightSum xDisp yDisp
  else ⟨weightSum, xDisp, yDisp⟩

/-- Unchecked inner loop of `compute_new_position_soa` for general `(useX, useY)` over `j ∈ [j0, limit)`. -/
private partial def newPositionSumsGenU (aRow wRow posX posY : FloatArray) (ha : aRow.size = posX.size)
    (hw : wRow.size = posX.size) (hy : posY.size = posX.size) (limit : USize) (hlim : limit ≤ posX.usize)
    (ux uy zero : Float) (useX useY : Bool) (j : USize) (weightSum xDisp yDisp : Float) : PositionSums :=
  if h : j < limit then
    have h1 : j < posX.usize := Nat.lt_of_lt_of_le h hlim
    have hx : j.toNat < posX.size := FloatArray.usize_lt_size h1
    let vx := posX.uget j hx
    let vy := posY.uget j (by omega)
    let wij := wRow.uget j (by omega)
    let weightSum := weightSum + wij
    let dx := ux - vx
    let dy := uy - vy
    let eucDist := Float.sqrt (dx * dx + dy * dy)
    if eucDist > zero then
      let d := aRow.uget j (by omega)
      let xDisp := if useX then xDisp + wij * (vx + d * dx / eucDist) else xDisp
      let yDisp := if useY then yDisp + wij * (vy + d * dy / eucDist) else yDisp
      newPositionSumsGenU aRow wRow posX posY ha hw hy limit hlim ux uy zero useX useY (j + 1) weightSum xDisp yDisp
    else
      newPositionSumsGenU aRow wRow posX posY ha hw hy limit hlim ux uy zero useX useY (j + 1) weightSum xDisp yDisp
  else ⟨weightSum, xDisp, yDisp⟩

/-- Checked fallback of `newPositionSums`. -/
private partial def newPositionSumsChecked (aRow wRow posX posY : FloatArray) (n nodeIdx : USize)
    (ux uy zero : Float) (useX useY : Bool) (j : USize) (weightSum xDisp yDisp : Float) : PositionSums :=
  if j >= n then ⟨weightSum, xDisp, yDisp⟩
  else if j == nodeIdx then
    newPositionSumsChecked aRow wRow posX posY n nodeIdx ux uy zero useX useY (j + 1) weightSum xDisp yDisp
  else
    let vx := fgetU posX j zero
    let vy := fgetU posY j zero
    let wij := fgetU wRow j zero
    let weightSum := weightSum + wij
    let dx := ux - vx
    let dy := uy - vy
    let eucDist := Float.sqrt (dx * dx + dy * dy)
    let d := fgetU aRow j zero
    let xDisp := if eucDist > zero && useX then xDisp + wij * (vx + d * dx / eucDist) else xDisp
    let yDisp := if eucDist > zero && useY then yDisp + wij * (vy + d * dy / eucDist) else yDisp
    newPositionSumsChecked aRow wRow posX posY n nodeIdx ux uy zero useX useY (j + 1) weightSum xDisp yDisp

/-- One Gauss-Seidel sweep of `execute` from node `i` on: every non-fixed node gets the new position
of `compute_new_position_soa` (weighted average of the positions suggested by all other nodes,
restricted by `DIMENSION`), later nodes see the updated positions of earlier ones. -/
private partial def sweep (a w : Array FloatArray) (fixed : Array Bool) (dim : Dimension) (n : USize)
    (zero : Float) (i : USize) (posX posY : FloatArray) : FloatArray × FloatArray :=
  if hi : i < n then
    if fixed[i.toNat]! then sweep a w fixed dim n zero (i + 1) posX posY
    else
      let ux := fgetU posX i zero
      let uy := fgetU posY i zero
      let aRow := a[i.toNat]!
      let wRow := w[i.toNat]!
      let s : PositionSums :=
        if h : aRow.size = posX.size ∧ wRow.size = posX.size ∧ posY.size = posX.size ∧ posX.usize = n then
          have hiLim : i ≤ posX.usize := by
            rw [h.2.2.2]
            exact Nat.le_of_lt hi
          have hnLim : n ≤ posX.usize := by rw [h.2.2.2]; exact Nat.le_refl _
          match dim with
          | .xy =>
            let s1 := newPositionSumsXYU aRow wRow posX posY h.1 h.2.1 h.2.2.1 i hiLim ux uy zero 0 zero zero zero
            newPositionSumsXYU aRow wRow posX posY h.1 h.2.1 h.2.2.1 n hnLim ux uy zero (i + 1) s1.weightSum s1.xDisp s1.yDisp
          | .x =>
            let s1 := newPositionSumsGenU aRow wRow posX posY h.1 h.2.1 h.2.2.1 i hiLim ux uy zero true false 0 zero zero zero
            newPositionSumsGenU aRow wRow posX posY h.1 h.2.1 h.2.2.1 n hnLim ux uy zero true false (i + 1) s1.weightSum s1.xDisp s1.yDisp
          | .y =>
            let s1 := newPositionSumsGenU aRow wRow posX posY h.1 h.2.1 h.2.2.1 i hiLim ux uy zero false true 0 zero zero zero
            newPositionSumsGenU aRow wRow posX posY h.1 h.2.1 h.2.2.1 n hnLim ux uy zero false true (i + 1) s1.weightSum s1.xDisp s1.yDisp
        else
          let useX := match dim with | .y => false | _ => true
          let useY := match dim with | .x => false | _ => true
          newPositionSumsChecked aRow wRow posX posY n i ux uy zero useX useY 0 zero zero zero
      let (nx, ny) : Float × Float := match dim with
        | .x => (s.xDisp / s.weightSum, uy)
        | .y => (ux, s.yDisp / s.weightSum)
        | .xy => (s.xDisp / s.weightSum, s.yDisp / s.weightSum)
      sweep a w fixed dim n zero (i + 1) (fsetU posX i nx) (fsetU posY i ny)
  else (posX, posY)

/-- `StressMajorization::execute(graph)`: iterates until `done`, then stores the positions in the
graph (nodes with `StressOptions.FIXED` keep their position). -/
def execute (m : StressMajorization) (graph : FGraph) : FGraph := Id.run do
  let n := graph.nodes.size
  if n <= 1 then return graph
  let mut posX := FloatArray.emptyWithCapacity n
  let mut posY := FloatArray.emptyWithCapacity n
  let mut nodeIds : Array Nat := Array.mkEmpty n
  let mut fixed : Array Bool := Array.mkEmpty n
  for nid in graph.nodes do
    let pos := graph.arena.nodePosition[nid.idx]!
    posX := posX.push pos.x
    posY := posY.push pos.y
    nodeIds := nodeIds.push (graph.arena.nodeId[nid.idx]!)
    fixed := fixed.push ((graph.arena.nodeProperties[nid.idx]!).getD StressOptions.FIXED false)
  let (a, w) := m.permutedRows nodeIds n
  let nu := n.toUSize
  let mut count : Int := 0
  let mut prevStress := computeStress a w posX posY n
  let mut curStress := Float.posInf
  while true do
    if count > 0 then prevStress := curStress
    let (posX', posY') := sweep a w fixed m.dim nu fl0p0 0 posX posY
    posX := posX'
    posY := posY'
    curStress := computeStress a w posX posY n
    if m.done count prevStress curStress then break
    count := count + 1
  let mut arena := graph.arena
  for i in [0:n] do
    let nid := graph.nodes[i]!
    arena := { arena with nodePosition := arena.nodePosition.modify nid.idx fun p =>
      { p with x := posX.get! i, y := posY.get! i } }
  return { graph with arena }

end StressMajorization

end Elk.Alg.Force.Stress
