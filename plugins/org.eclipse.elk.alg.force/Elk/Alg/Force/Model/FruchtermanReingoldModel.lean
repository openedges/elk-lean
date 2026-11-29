import Elk.Alg.Force.Model.AbstractForceModel
import Elk.Core.Util.FloatConst
import Elk.Core.Util.Sort
open Elk.Core.Util.FloatConst
/-!
# `org.eclipse.elk.alg.force.model.FruchtermanReingoldModel`

Port of `fruchterman_reingold_model.rs` (elk-rs): the Fruchterman-Reingold model with a linearly
decreasing temperature. elk-rs overrides the generic `layout` of the trait with a flat-array version
(the "SoA-optimized" layout); this port follows that version exactly, because it differs from the
generic loop: it calls `avoid_same_position`/wiggles particles at identical positions, it cools the
temperature before computing the forces of an iteration, and the trait's `calc_displacement` is never
used for this model (so it is not ported).

Iteration structure of one iteration (Rust order):
1. positions are written back to the arena, `AbstractForceModel.iterationDone` refreshes labels and
   bend points, the temperature is lowered by `threshold`, positions are read again;
2. for every particle `v` (index order nodes, labels, bend points) and every other particle `u`: if both
   are at the same position they are separated (bend points through the arena and
   `avoidSamePosition`, other particles by wiggling the local copies until they differ), then
   `force = repulsive(d, k) * priority(u) - attractive(d, k) * connection(u, v)` scaled by
   `temperature / length` is added to the displacement of `v` (`d` = distance minus both radii, at
   least 0);
3. displacements are bounded by `dispBound` and added to the positions.

Java's lists hold objects (FEL): a label of an edge that `ComponentsProcessor.split` lists twice is the
same particle at two entries of `getParticles()` (`ParticleIdentity`). Its entries share one position
(a separation of one entry moves all), the pair loop skips the other entries (Java `u != v`), the rows
of all entries accumulate one displacement (stored at the first entry), and the update moves it once
(the later entries add the reset zero vector).

Known deviations from Java's `calcDisplacement`, all for degenerate coordinates only (kept because the
Java forms cost about 10% of the force layout in the inner loop): a pair whose distance underflows to
0 exerts no force (Java divides by 0), `d` is 0 for a NaN distance (Java `Math.max(0, NaN)` is NaN),
and the scan's same-position test is `==` (equal infinite coordinates are tested again with Java's
`pu.x - pv.x == 0` before they are wiggled).
-/

namespace Elk.Alg.Force.Model

open Elk.Graph Elk.Core.Math Elk.Core.Util Elk.Alg.Force.Graph Elk.Alg.Force.Options

/-- `SPACING_FACTOR`. -/
def FR_SPACING_FACTOR : Float := 0.01
/-- `ZERO_FACTOR`: force factor used when two particles touch (distance 0). -/
def FR_ZERO_FACTOR : Float := 100.0

/-- elk-rs `FruchtermanReingoldModel`: temperature, its decrement per iteration and the ideal edge
length `k`. -/
structure FruchtermanReingoldModel where
  temperature : Float := fl0p0
  threshold : Float := fl0p0
  k : Float := fl0p0

namespace FruchtermanReingoldModel

/-- `FruchtermanReingoldModel::repulsive(d, k)`. -/
def repulsive (d k : Float) : Float :=
  if d > 0.0 then k * k / d else k * k * FR_ZERO_FACTOR

/-- `FruchtermanReingoldModel::attractive(d, k)`. -/
def attractive (d k : Float) : Float := d * d / k

/-- `initialize_model`: temperature (0.001), threshold (`temperature / iterations`) and `k`
(`sqrt(area / (2 n)) * spacing * 0.01`, `spacing` = `SPACING_NODE_NODE`). -/
def initializeModel (g : FGraph) : FruchtermanReingoldModel := Id.run do
  let temperature := g.props.getD ForceOptions.TEMPERATURE fl0p001
  let iterations := g.props.getD ForceOptions.ITERATIONS 300
  -- Java `temperature / iterations`: `iterations = 0` gives an infinite threshold (one iteration at
  -- temperature `-∞`, Java's NaN/∞ positions). A negative count makes the temperature grow and Java
  -- never terminates; elk-lean keeps the elk-rs guard (one iteration) for it.
  let threshold := if iterations >= 0 then temperature / Float.ofInt iterations else temperature
  let n := g.nodes.size.toFloat
  let mut totalWidth := fl0p0
  let mut totalHeight := fl0p0
  for nid in g.nodes do
    totalWidth := totalWidth + (g.arena.nodeSize[nid.idx]!).x
    totalHeight := totalHeight + (g.arena.nodeSize[nid.idx]!).y
  let area := totalWidth * totalHeight
  let spacing := g.props.getD ForceOptions.SPACING_NODE_NODE fl80p0
  let c := spacing * FR_SPACING_FACTOR
  let k := if n > fl0p0 then Float.sqrt (area / (fl2p0 * n)) * c else fl0p0
  return { temperature, threshold, k }

/-- An index below `a.usize` is in bounds. -/
private theorem arrayUsizeLtSize {α : Type} {a : Array α} {i : USize} (h : i < a.usize) :
    i.toNat < a.size := by
  have h1 : i.toNat < a.usize.toNat := (USize.lt_iff_toNat_lt).mp h
  have h2 : a.usize.toNat ≤ a.size := by
    simp only [Array.usize, Nat.toUSize]
    exact Nat.mod_le _ _
  omega

/-- Particle data extracted from the arena for the flat-array loops. Connections are stored as a
sparse CSR of strictly positive off-diagonal weights (`adjOff`, `adjIdx`, `adjW`) instead of a
dense $n \times n$ matrix, avoiding $O(n^2)$ setup and memory loads on sparse graphs. Indices use
`Array UInt32` (unboxed tagged scalars on 64-bit, with branchless/call-free `.toUSize`). -/
private structure Flat where
  particles : Array FParticleId
  radii : FloatArray
  /-- `PRIORITY` of every particle as a float (`priority as f64`, converted once). -/
  priorities : FloatArray
  /-- Whether every particle has `priority == 1.0`. -/
  allUnitPriority : Bool
  /-- CSR row offsets (`size = n + 1`): row `vi`'s positive off-diagonal connections occupy
  `[adjOff[vi], adjOff[vi + 1])` in `adjIdx`/`adjW`, sorted strictly ascending by `adjIdx`. -/
  adjOff : Array UInt32
  /-- Sorted connected neighbor particle indices (`u != vi`) for each row. -/
  adjIdx : Array UInt32
  /-- Positive connection weights (`Float.ofInt conn > 0.0`) parallel to `adjIdx`. -/
  adjW : FloatArray

private def extractFlat (g : FGraph) : Flat := Id.run do
  let particles := g.particleIds
  let n := particles.size
  let numNodes := g.nodes.size
  let numLabels := g.labels.size
  let bendBase := numNodes + numLabels
  let mut radii := FloatArray.emptyWithCapacity n
  let mut priorities := FloatArray.emptyWithCapacity n
  let mut allUnitPriority := true
  for p in particles do
    radii := radii.push (g.arena.particleRadius p)
    let prio := Float.ofInt ((g.arena.particleProperties p).getD ForceOptions.PRIORITY 1)
    if prio != fl1p0 then allUnitPriority := false
    priorities := priorities.push prio
  -- Map `nodeId -> particle index` for nodes (detecting any duplicate `nodeId`).
  let mut partOfId : Array Nat := Array.replicate numNodes numNodes
  let mut hasDupId := false
  for i in [0:numNodes] do
    let id := g.arena.nodeId[(g.nodes[i]!).idx]!
    if id < numNodes then
      if partOfId[id]! != numNodes then hasDupId := true
      else partOfId := partOfId.set! id i
  let mut adjOff : Array UInt32 := Array.mkEmpty (n + 1)
  let mut adjIdx : Array UInt32 := Array.mkEmpty (g.edges.size * 2)
  let mut adjW : FloatArray := FloatArray.emptyWithCapacity (g.edges.size * 2)
  -- Node rows `[0, numNodes)`: equivalent to `calcAdjacency` + `getConnection` filtered to `conn > 0`.
  if !hasDupId then
    let mut nbrs : Array (Array (Nat × Int)) := Array.replicate numNodes #[]
    for eid in g.edges do
      let sourceId := (g.arena.edgeSource[eid.idx]!).map fun nid => g.arena.nodeId[nid.idx]!
      let targetId := (g.arena.edgeTarget[eid.idx]!).map fun nid => g.arena.nodeId[nid.idx]!
      if let (some sid, some tid) := (sourceId, targetId) then
        if sid < numNodes && tid < numNodes && sid != tid then
          let pu := partOfId[sid]!
          let pv := partOfId[tid]!
          if pu < numNodes && pv < numNodes then
            let prio := (g.arena.edgeProperties[eid.idx]!).getD ForceOptions.PRIORITY 1
            if prio != 0 then
              nbrs := nbrs.modify pu (·.push (pv, prio))
              nbrs := nbrs.modify pv (·.push (pu, prio))
    for v in [0:numNodes] do
      adjOff := adjOff.push adjIdx.size.toUInt32
      let row := nbrs[v]!
      if !row.isEmpty then
        let sorted := stableSort row (fun a b => compare a.1 b.1)
        let mut curU := sorted[0]!.1
        let mut curW := sorted[0]!.2
        for k in [1:sorted.size] do
          let (u, w) := sorted[k]!
          if u == curU then
            curW := curW + w
          else
            if curW > 0 then
              adjIdx := adjIdx.push curU.toUInt32
              adjW := adjW.push (Float.ofInt curW)
            curU := u
            curW := w
        if curW > 0 then
          adjIdx := adjIdx.push curU.toUInt32
          adjW := adjW.push (Float.ofInt curW)
  else
    let gAdj := g.calcAdjacency
    for v in [0:numNodes] do
      adjOff := adjOff.push adjIdx.size.toUInt32
      for u in [0:numNodes] do
        if u != v then
          let conn := gAdj.getConnection particles[u]! particles[v]!
          if conn > 0 then
            adjIdx := adjIdx.push u.toUInt32
            adjW := adjW.push (Float.ofInt conn)
  -- Label rows `[numNodes, bendBase)`: labels never have nonzero connections.
  for _ in [0:numLabels] do
    adjOff := adjOff.push adjIdx.size.toUInt32
  -- Bend point rows `[bendBase, n)`: connected to other bend points of the same edge with edge priority.
  if !g.bendpoints.isEmpty then
    let mut bendsByEdge : Array (Array UInt32) := Array.replicate g.arena.edgeCount #[]
    for k in [0:g.bendpoints.size] do
      if let some eid := g.arena.bendEdge[(g.bendpoints[k]!).idx]! then
        if eid.idx < bendsByEdge.size then
          bendsByEdge := bendsByEdge.modify eid.idx (·.push (bendBase + k).toUInt32)
    for k in [0:g.bendpoints.size] do
      let vi := (bendBase + k).toUInt32
      adjOff := adjOff.push adjIdx.size.toUInt32
      if let some eid := g.arena.bendEdge[(g.bendpoints[k]!).idx]! then
        let prio := (g.arena.edgeProperties[eid.idx]!).getD ForceOptions.PRIORITY 1
        if prio > 0 && eid.idx < bendsByEdge.size then
          let w := Float.ofInt prio
          for u in bendsByEdge[eid.idx]! do
            if u != vi then
              adjIdx := adjIdx.push u
              adjW := adjW.push w
  adjOff := adjOff.push adjIdx.size.toUInt32
  return { particles, radii, priorities, allUnitPriority, adjOff, adjIdx, adjW }

/-- Particle positions as flat coordinate arrays. -/
private def readPositions (g : FGraph) (particles : Array FParticleId) : FloatArray × FloatArray := Id.run do
  let mut px := FloatArray.emptyWithCapacity particles.size
  let mut py := FloatArray.emptyWithCapacity particles.size
  for p in particles do
    let pos := g.arena.particlePosition p
    px := px.push pos.x
    py := py.push pos.y
  return (px, py)

/-- Writes flat positions back to the arena. -/
private def writePositions (g : FGraph) (particles : Array FParticleId) (px py : FloatArray) : FGraph :=
  Id.run do
    let mut arena := g.arena
    for i in [0:particles.size] do
      arena := arena.setParticlePosition particles[i]! ⟨px.get! i, py.get! i⟩
    return { g with arena }

/-- `isBend`. -/
private def isBend : FParticleId → Bool
  | .bend _ => true
  | _ => false

/-- Whether `AbstractForceModel.iterationDone` can move anything: some edge of the graph has labels or
bend points. Without them it leaves the arena unchanged, so the write-back and re-read of the
positions around it are skipped (they would read back the written values). -/
private def needsRefresh (g : FGraph) : Bool :=
  g.edges.any fun e =>
    !(g.arena.edgeLabels[e.idx]!).isEmpty || !(g.arena.edgeBendpoints[e.idx]!).isEmpty

/-- Result of `scanForces`: where it stopped (`n` = done), the accumulated displacement, and the
threaded 3-slot scratch buffer `buf` reused by `scanChunkU`/`scanChunkUnitU` without allocation. -/
private structure ScanResult where
  buf : FloatArray
  stop : USize
  ax : Float
  ay : Float
  deriving Inhabited

/-- Result of `scanChunkSlowU` (does not touch `buf`). -/
private structure SlowResult where
  stop : USize
  ax : Float
  ay : Float
  deriving Inhabited

/-- Advances the CSR cursor `c` within `[c, cHi)` to the first entry with `adjIdx[c] >= target`. -/
private partial def seekCsr (adjIdx : Array UInt32) (c cHi target : USize) : USize :=
  if h : c < adjIdx.usize then
    if c < cHi then
      if (adjIdx.uget c (arrayUsizeLtSize h)).toUSize < target then seekCsr adjIdx (c + 1) cHi target
      else c
    else c
  else c

/-- Looks up the connection weight of `target` in the sorted CSR slice `[cLo, cHi)` (`zero` if absent). -/
private partial def lookupCsr (adjIdx : Array UInt32) (adjW : FloatArray) (c cHi target : USize)
    (zero : Float) : Float :=
  if h : c < adjIdx.usize then
    if c < cHi then
      let a := (adjIdx.uget c (arrayUsizeLtSize h)).toUSize
      if a < target then lookupCsr adjIdx adjW (c + 1) cHi target zero
      else if a == target then fgetU adjW c zero
      else zero
    else zero
  else zero

/-- Clamps `limit` downwards to `adjIdx[c]` if `c < cHi` and `adjIdx[c] < limit`. -/
@[inline] private def clampAdj (adjIdx : Array UInt32) (c cHi limit : USize) : USize :=
  if h : c < adjIdx.usize then
    if c < cHi then
      let a := (adjIdx.uget c (arrayUsizeLtSize h)).toUSize
      if a < limit then a else limit
    else limit
  else limit

private theorem clampAdj_le {adjIdx : Array UInt32} {c cHi limit : USize} {sz : Nat}
    (hlim : limit.toNat ≤ sz) : (clampAdj adjIdx c cHi limit).toNat ≤ sz := by
  dsimp only [clampAdj]
  split
  · split
    · split
      · rename_i hlt; have := USize.lt_iff_toNat_lt.mp hlt; omega
      · exact hlim
    · exact hlim
  · exact hlim

/-- Next boundary index (`<= px.usize`) where the pure repulsive scan stops: either the next
connected neighbor `adjIdx[c]`, self `vi` (when `ui < vi`), or end-of-row `n`. -/
@[inline] private def nextSegHi (adjIdx : Array UInt32) (vi n c cHi ui : USize) : USize :=
  let limit := if ui < vi then vi else n
  clampAdj adjIdx c cHi limit

private theorem nextSegHi_le {adjIdx : Array UInt32} {vi n c cHi ui : USize} {sz : Nat}
    (hvi : vi.toNat ≤ sz) (hn : n.toNat ≤ sz) :
    (nextSegHi adjIdx vi n c cHi ui).toNat ≤ sz := by
  dsimp only [nextSegHi]
  apply clampAdj_le
  split <;> assumption

/-- Computes the force of a single separated pair `(vi, ui)` without a same-position test
(`check = false` resume step after `avoidSamePosition`/wiggle). -/
private def stepPairNoCheck (px py radii priorities : FloatArray) (adjIdx : Array UInt32)
    (adjW : FloatArray) (cLo cHi ui : USize) (pxv pyv rv k kk kk0 temperature zero ax ay : Float) :
    Float × Float :=
  let pxu := fgetU px ui zero
  let pyu := fgetU py ui zero
  let ddx := pxv - pxu
  let ddy := pyv - pyu
  let length := Float.sqrt (ddx * ddx + ddy * ddy)
  if length == zero then (ax, ay)
  else
    let d0 := length - fgetU radii ui zero - rv
    let (d, repulsive) := if d0 > zero then (d0, kk / d0) else (zero, kk0)
    let force := repulsive * fgetU priorities ui zero
    let connection := lookupCsr adjIdx adjW cLo cHi ui zero
    let force := if connection > zero then force - d * d / k * connection else force
    let s := force * temperature / length
    (ax + ddx * s, ay + ddy * s)

/-- Writes `(ax, ay, badFlag)` in place into the 3-slot exclusive scratch buffer `buf`
(zero heap allocation when `buf` is unshared). -/
@[inline] private def writeChunkBuf (buf : FloatArray) (ax ay : Float) (bad : UInt64)
    (zero one : Float) : FloatArray :=
  let b0 := fsetU buf 0 ax
  let b1 := fsetU b0 1 ay
  fsetU b1 2 (if bad == 0 then zero else one)

/-- Branchless, early-exit-free repulsive scan over an unconnected non-self segment `[ui, hi)`.
Because it has a single canonical loop without early exits, LLVM auto-vectorizes it (e.g. 2-wide
NEON `fsqrt.2d`/`fdiv.2d`) while preserving exact IEEE-754 scalar reduction order on `ax`/`ay`.
Results `(ax, ay, badFlag)` are written in place into the 3-slot scratch buffer `buf` (zero heap
allocations per chunk). If `badFlag != 0.0`, the caller replays `[ui, hi)` with `scanChunkSlowU`. -/
@[noinline] private partial def scanChunkU (px py radii priorities : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size) (hp : priorities.size = px.size)
    (pxv pyv rv kk kk0 temperature zero one : Float)
    (hi : USize) (hhi : hi.toNat ≤ px.size)
    (ui : USize) (ax ay : Float) (bad : UInt64) (buf : FloatArray) : FloatArray :=
  if h : ui < hi then
    have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let ddx := pxv - px.uget ui hx
    let ddy := pyv - py.uget ui (by omega)
    let dist2 := ddx * ddx + ddy * ddy
    let bad' := bad ||| (if dist2 > zero then 0 else 1)
    let length := Float.sqrt dist2
    let d0 := length - radii.uget ui (by omega) - rv
    let repulsive := if d0 > zero then kk / d0 else kk0
    let force := repulsive * priorities.uget ui (by omega)
    let s := force * temperature / length
    scanChunkU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero one hi hhi (ui + 1)
      (ax + ddx * s) (ay + ddy * s) bad' buf
  else writeChunkBuf buf ax ay bad zero one

/-- Unit-priority specialization of `scanChunkU` (omits the `priorities` load and `* 1.0`). -/
@[noinline] private partial def scanChunkUnitU (px py radii : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size)
    (pxv pyv rv kk kk0 temperature zero one : Float)
    (hi : USize) (hhi : hi.toNat ≤ px.size)
    (ui : USize) (ax ay : Float) (bad : UInt64) (buf : FloatArray) : FloatArray :=
  if h : ui < hi then
    have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let ddx := pxv - px.uget ui hx
    let ddy := pyv - py.uget ui (by omega)
    let dist2 := ddx * ddx + ddy * ddy
    let bad' := bad ||| (if dist2 > zero then 0 else 1)
    let length := Float.sqrt dist2
    let d0 := length - radii.uget ui (by omega) - rv
    let repulsive := if d0 > zero then kk / d0 else kk0
    let s := repulsive * temperature / length
    scanChunkUnitU px py radii hy hr pxv pyv rv kk kk0 temperature zero one hi hhi (ui + 1)
      (ax + ddx * s) (ay + ddy * s) bad' buf
  else writeChunkBuf buf ax ay bad zero one

/-- Exact scalar fallback for an unconnected non-self segment `[ui, hi)` when `scanChunkU` detects
`!(dist2 > 0.0)` (coinciding particle, underflow, or NaN). -/
private partial def scanChunkSlowU (px py radii priorities : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size) (hp : priorities.size = px.size)
    (pxv pyv rv kk kk0 temperature zero : Float)
    (hi : USize) (hhi : hi.toNat ≤ px.size)
    (ui : USize) (ax ay : Float) : SlowResult :=
  if h : ui < hi then
    have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let pxu := px.uget ui hx
    let pyu := py.uget ui (by omega)
    if pxu == pxv && pyu == pyv then ⟨ui, ax, ay⟩
    else
      let ddx := pxv - pxu
      let ddy := pyv - pyu
      let length := Float.sqrt (ddx * ddx + ddy * ddy)
      if length == zero then
        scanChunkSlowU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero hi hhi
          (ui + 1) ax ay
      else
        let d0 := length - radii.uget ui (by omega) - rv
        let repulsive := if d0 > zero then kk / d0 else kk0
        let force := repulsive * priorities.uget ui (by omega)
        let s := force * temperature / length
        scanChunkSlowU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero hi hhi
          (ui + 1) (ax + ddx * s) (ay + ddy * s)
  else ⟨hi, ax, ay⟩

/-- The displacement of particle `vi` caused by the particles `ui, ui + 1, …, n - 1` (the inner pair
loop of `layout`), accumulated onto `(ax, ay)` in loop order, using sparse CSR connections.

Splits each row around `vi` and its connected neighbors `adjIdx[c]`, dispatching unconnected
segments (`>= 8` elements) to the vectorizable branchless `scanChunkU` (writing results in place
into `buf` with zero heap allocation, and replaying via `scanChunkSlowU` on `!(dist2 > 0.0)`).
Marked `@[noinline]` to prevent Lean IR inlining into `forceRows`/`layout`. -/
@[noinline] private partial def scanForcesU (px py radii priorities : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size) (hp : priorities.size = px.size)
    (adjIdx : Array UInt32) (adjW : FloatArray) (vi : USize) (hvi : vi.toNat ≤ px.size)
    (pxv pyv rv k kk kk0 temperature zero one : Float) (c cHi segHi : USize)
    (hseg : segHi.toNat ≤ px.size) (ui : USize) (ax ay : Float) (buf : FloatArray) : ScanResult :=
  if h : ui < segHi then
    if segHi - ui >= 8 then
      let buf := scanChunkU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero one
        segHi hseg ui ax ay 0 buf
      if fgetU buf 2 zero == zero then
        scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
          temperature zero one c cHi segHi hseg segHi (fgetU buf 0 zero) (fgetU buf 1 zero) buf
      else
        let slow := scanChunkSlowU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero
          segHi hseg ui ax ay
        if slow.stop < segHi then ⟨buf, slow.stop, slow.ax, slow.ay⟩
        else
          scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg segHi slow.ax slow.ay buf
    else
      have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hseg
      let pxu := px.uget ui hx
      let pyu := py.uget ui (by omega)
      let ddx := pxv - pxu
      let ddy := pyv - pyu
      let dist2 := ddx * ddx + ddy * ddy
      if dist2 > zero then
        let length := Float.sqrt dist2
        let d0 := length - radii.uget ui (by omega) - rv
        let repulsive := if d0 > zero then kk / d0 else kk0
        let force := repulsive * priorities.uget ui (by omega)
        let s := force * temperature / length
        scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
          temperature zero one c cHi segHi hseg (ui + 1) (ax + ddx * s) (ay + ddy * s) buf
      else if pxu == pxv && pyu == pyv then ⟨buf, ui, ax, ay⟩
      else
        let length := Float.sqrt dist2
        if length == zero then
          scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg (ui + 1) ax ay buf
        else
          let d0 := length - radii.uget ui (by omega) - rv
          let repulsive := if d0 > zero then kk / d0 else kk0
          let force := repulsive * priorities.uget ui (by omega)
          let s := force * temperature / length
          scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg (ui + 1) (ax + ddx * s) (ay + ddy * s) buf
  else if hlt : ui < px.usize then
    have hn : px.usize.toNat ≤ px.size := by
      simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
    if ui == vi then
      let ui' := ui + 1
      let segHi' := nextSegHi adjIdx vi px.usize c cHi ui'
      scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
        temperature zero one c cHi segHi' (nextSegHi_le hvi hn) ui' ax ay buf
    else
      have hx : ui.toNat < px.size := FloatArray.usize_lt_size hlt
      let pxu := px.uget ui hx
      let pyu := py.uget ui (by omega)
      if pxu == pxv && pyu == pyv then ⟨buf, ui, ax, ay⟩
      else
        let ddx := pxv - pxu
        let ddy := pyv - pyu
        let length := Float.sqrt (ddx * ddx + ddy * ddy)
        let ui1 := ui + 1
        let ui' := if ui1 == vi then ui1 + 1 else ui1
        let c' := c + 1
        let segHi' := nextSegHi adjIdx vi px.usize c' cHi ui'
        if length == zero then
          scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c' cHi segHi' (nextSegHi_le hvi hn) ui' ax ay buf
        else
          let d0 := length - radii.uget ui (by omega) - rv
          let (d, repulsive) := if d0 > zero then (d0, kk / d0) else (zero, kk0)
          let w := fgetU adjW c zero
          let force := repulsive * priorities.uget ui (by omega) - d * d / k * w
          let s := force * temperature / length
          scanForcesU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c' cHi segHi' (nextSegHi_le hvi hn) ui' (ax + ddx * s) (ay + ddy * s) buf
  else ⟨buf, px.usize, ax, ay⟩

/-- Specialization of `scanForcesU` when every particle has `priority == 1.0`: dispatches
unconnected segments (`>= 8` elements) to `scanChunkUnitU` using the 3-slot in-place buffer `buf`.
Marked `@[noinline]` to prevent Lean IR inlining into `forceRows`/`layout`. -/
@[noinline] private partial def scanForcesUnitU (px py radii priorities : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size) (hp : priorities.size = px.size)
    (adjIdx : Array UInt32) (adjW : FloatArray) (vi : USize) (hvi : vi.toNat ≤ px.size)
    (pxv pyv rv k kk kk0 temperature zero one : Float) (c cHi segHi : USize)
    (hseg : segHi.toNat ≤ px.size) (ui : USize) (ax ay : Float) (buf : FloatArray) : ScanResult :=
  if h : ui < segHi then
    if segHi - ui >= 8 then
      let buf := scanChunkUnitU px py radii hy hr pxv pyv rv kk kk0 temperature zero one
        segHi hseg ui ax ay 0 buf
      if fgetU buf 2 zero == zero then
        scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
          temperature zero one c cHi segHi hseg segHi (fgetU buf 0 zero) (fgetU buf 1 zero) buf
      else
        let slow := scanChunkSlowU px py radii priorities hy hr hp pxv pyv rv kk kk0 temperature zero
          segHi hseg ui ax ay
        if slow.stop < segHi then ⟨buf, slow.stop, slow.ax, slow.ay⟩
        else
          scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg segHi slow.ax slow.ay buf
    else
      have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hseg
      let pxu := px.uget ui hx
      let pyu := py.uget ui (by omega)
      let ddx := pxv - pxu
      let ddy := pyv - pyu
      let dist2 := ddx * ddx + ddy * ddy
      if dist2 > zero then
        let length := Float.sqrt dist2
        let d0 := length - radii.uget ui (by omega) - rv
        let repulsive := if d0 > zero then kk / d0 else kk0
        let s := repulsive * temperature / length
        scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
          temperature zero one c cHi segHi hseg (ui + 1) (ax + ddx * s) (ay + ddy * s) buf
      else if pxu == pxv && pyu == pyv then ⟨buf, ui, ax, ay⟩
      else
        let length := Float.sqrt dist2
        if length == zero then
          scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg (ui + 1) ax ay buf
        else
          let d0 := length - radii.uget ui (by omega) - rv
          let repulsive := if d0 > zero then kk / d0 else kk0
          let s := repulsive * temperature / length
          scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c cHi segHi hseg (ui + 1) (ax + ddx * s) (ay + ddy * s) buf
  else if hlt : ui < px.usize then
    have hn : px.usize.toNat ≤ px.size := by
      simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
    if ui == vi then
      let ui' := ui + 1
      let segHi' := nextSegHi adjIdx vi px.usize c cHi ui'
      scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
        temperature zero one c cHi segHi' (nextSegHi_le hvi hn) ui' ax ay buf
    else
      have hx : ui.toNat < px.size := FloatArray.usize_lt_size hlt
      let pxu := px.uget ui hx
      let pyu := py.uget ui (by omega)
      if pxu == pxv && pyu == pyv then ⟨buf, ui, ax, ay⟩
      else
        let ddx := pxv - pxu
        let ddy := pyv - pyu
        let length := Float.sqrt (ddx * ddx + ddy * ddy)
        let ui1 := ui + 1
        let ui' := if ui1 == vi then ui1 + 1 else ui1
        let c' := c + 1
        let segHi' := nextSegHi adjIdx vi px.usize c' cHi ui'
        if length == zero then
          scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c' cHi segHi' (nextSegHi_le hvi hn) ui' ax ay buf
        else
          let d0 := length - radii.uget ui (by omega) - rv
          let (d, repulsive) := if d0 > zero then (d0, kk / d0) else (zero, kk0)
          let w := fgetU adjW c zero
          let force := repulsive - d * d / k * w
          let s := force * temperature / length
          scanForcesUnitU px py radii priorities hy hr hp adjIdx adjW vi hvi pxv pyv rv k kk kk0
            temperature zero one c' cHi segHi' (nextSegHi_le hvi hn) ui' (ax + ddx * s) (ay + ddy * s) buf
  else ⟨buf, px.usize, ax, ay⟩

/-- Next boundary index (`<= px.usize`) where a simultaneous two-row (`vi`, `vi1`) pure repulsive
scan stops: self `vi`/`vi1`, the next connected neighbor of either row, or end-of-row `n`. -/
@[inline] private def nextSegHi2 (adjIdx : Array UInt32) (vi vi1 n c0 cHi0 c1 cHi1 ui : USize) :
    USize :=
  let lim0 := if ui <= vi then vi else if ui <= vi1 then vi1 else n
  clampAdj adjIdx c1 cHi1 (clampAdj adjIdx c0 cHi0 lim0)

private theorem nextSegHi2_le {adjIdx : Array UInt32} {vi vi1 n c0 cHi0 c1 cHi1 ui : USize}
    {sz : Nat} (hvi : vi.toNat ≤ sz) (hvi1 : vi1.toNat ≤ sz) (hn : n.toNat ≤ sz) :
    (nextSegHi2 adjIdx vi vi1 n c0 cHi0 c1 cHi1 ui).toNat ≤ sz := by
  dsimp only [nextSegHi2]
  apply clampAdj_le
  apply clampAdj_le
  split
  · exact hvi
  · split <;> assumption

/-- Writes `(ax0, ay0, ax1, ay1, badFlag)` in place into the 5-slot exclusive scratch buffer `buf`. -/
@[inline] private def writeChunkBuf2 (buf : FloatArray) (ax0 ay0 ax1 ay1 : Float) (bad : UInt64)
    (zero one : Float) : FloatArray :=
  let b0 := fsetU buf 0 ax0
  let b1 := fsetU b0 1 ay0
  let b2 := fsetU b1 2 ax1
  let b3 := fsetU b2 3 ay1
  fsetU b3 4 (if bad == 0 then zero else one)

/-- Branchless, early-exit-free repulsive scan over an unconnected non-self segment `[ui, hi)`
for TWO rows (`vi` and `vi + 1`) simultaneously (unit-priority specialization). Loads `px[u]`,
`py[u]`, `radii[u]` once per pair of rows and runs 4 independent in-order IEEE-754 `fadd`
chains (`ax0, ay0, ax1, ay1`), breaking the single-row `fadd` latency bottleneck while staying
100% bit-for-bit identical. Writes results into the 5-slot `buf` with zero heap allocation. -/
@[noinline] private partial def scanChunk2UnitU (px py radii : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size)
    (pxv0 pyv0 rv0 pxv1 pyv1 rv1 kk kk0 temperature zero one : Float)
    (hi : USize) (hhi : hi.toNat ≤ px.size)
    (ui : USize) (ax0 ay0 ax1 ay1 : Float) (bad : UInt64) (buf : FloatArray) : FloatArray :=
  if h : ui < hi then
    have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hhi
    let pxu := px.uget ui hx
    let pyu := py.uget ui (by omega)
    let ru := radii.uget ui (by omega)
    let ddx0 := pxv0 - pxu
    let ddy0 := pyv0 - pyu
    let dist2_0 := ddx0 * ddx0 + ddy0 * ddy0
    let ddx1 := pxv1 - pxu
    let ddy1 := pyv1 - pyu
    let dist2_1 := ddx1 * ddx1 + ddy1 * ddy1
    let bad' := bad ||| (if dist2_0 * dist2_1 > zero then 0 else 1)
    let len0 := Float.sqrt dist2_0
    let len1 := Float.sqrt dist2_1
    let d0_0 := len0 - ru - rv0
    let d0_1 := len1 - ru - rv1
    let rep0 := if d0_0 > zero then kk / d0_0 else kk0
    let rep1 := if d0_1 > zero then kk / d0_1 else kk0
    let s0 := rep0 * temperature / len0
    let s1 := rep1 * temperature / len1
    scanChunk2UnitU px py radii hy hr pxv0 pyv0 rv0 pxv1 pyv1 rv1 kk kk0 temperature zero one
      hi hhi (ui + 1) (ax0 + ddx0 * s0) (ay0 + ddy0 * s0) (ax1 + ddx1 * s1) (ay1 + ddy1 * s1)
      bad' buf
  else writeChunkBuf2 buf ax0 ay0 ax1 ay1 bad zero one

/-- Simultaneous two-row CSR scan for rows `vi` and `vi1 = vi + 1` (unit-priority, non-repeated).
Returns the 5-slot `buf`: `buf[4] == 0.0` indicates both rows completed cleanly with results in
`buf[0..3]`; `buf[4] != 0.0` indicates a coinciding pair, underflow or NaN occurred in either row,
in which case the caller discards `buf[0..3]` and falls back to the exact single-row `scanForces`.
Marked `@[noinline]` to prevent Lean IR inlining into `forceRows`/`layout`. -/
@[noinline] private partial def scanTwoRowsUnitU (px py radii : FloatArray)
    (hy : py.size = px.size) (hr : radii.size = px.size)
    (adjIdx : Array UInt32) (adjW : FloatArray)
    (vi vi1 : USize) (hvi : vi.toNat ≤ px.size) (hvi1 : vi1.toNat ≤ px.size)
    (pxv0 pyv0 rv0 pxv1 pyv1 rv1 k kk kk0 temperature zero one : Float)
    (c0 cHi0 c1 cHi1 segHi : USize) (hseg : segHi.toNat ≤ px.size)
    (ui : USize) (ax0 ay0 ax1 ay1 : Float) (buf : FloatArray) : FloatArray :=
  if h : ui < segHi then
    if segHi - ui >= 4 then
      let buf := scanChunk2UnitU px py radii hy hr pxv0 pyv0 rv0 pxv1 pyv1 rv1 kk kk0
        temperature zero one segHi hseg ui ax0 ay0 ax1 ay1 0 buf
      if fgetU buf 4 zero == zero then
        scanTwoRowsUnitU px py radii hy hr adjIdx adjW vi vi1 hvi hvi1
          pxv0 pyv0 rv0 pxv1 pyv1 rv1 k kk kk0 temperature zero one c0 cHi0 c1 cHi1 segHi hseg
          segHi (fgetU buf 0 zero) (fgetU buf 1 zero) (fgetU buf 2 zero) (fgetU buf 3 zero) buf
      else buf
    else
      have hx : ui.toNat < px.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hseg
      let pxu := px.uget ui hx
      let pyu := py.uget ui (by omega)
      let ru := radii.uget ui (by omega)
      let ddx0 := pxv0 - pxu
      let ddy0 := pyv0 - pyu
      let dist2_0 := ddx0 * ddx0 + ddy0 * ddy0
      let ddx1 := pxv1 - pxu
      let ddy1 := pyv1 - pyu
      let dist2_1 := ddx1 * ddx1 + ddy1 * ddy1
      if dist2_0 > zero && dist2_1 > zero then
        let len0 := Float.sqrt dist2_0
        let len1 := Float.sqrt dist2_1
        let d0_0 := len0 - ru - rv0
        let d0_1 := len1 - ru - rv1
        let rep0 := if d0_0 > zero then kk / d0_0 else kk0
        let rep1 := if d0_1 > zero then kk / d0_1 else kk0
        let s0 := rep0 * temperature / len0
        let s1 := rep1 * temperature / len1
        scanTwoRowsUnitU px py radii hy hr adjIdx adjW vi vi1 hvi hvi1
          pxv0 pyv0 rv0 pxv1 pyv1 rv1 k kk kk0 temperature zero one c0 cHi0 c1 cHi1 segHi hseg
          (ui + 1) (ax0 + ddx0 * s0) (ay0 + ddy0 * s0) (ax1 + ddx1 * s1) (ay1 + ddy1 * s1) buf
      else fsetU buf 4 one
  else if hlt : ui < px.usize then
    have hx : ui.toNat < px.size := FloatArray.usize_lt_size hlt
    have hn : px.usize.toNat ≤ px.size := by
      simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
    let pxu := px.uget ui hx
    let pyu := py.uget ui (by omega)
    let ru := radii.uget ui (by omega)
    let conn0 :=
      if hc0 : c0 < adjIdx.usize then
        c0 < cHi0 && (adjIdx.uget c0 (arrayUsizeLtSize hc0)).toUSize == ui
      else false
    let c0' := if conn0 then c0 + 1 else c0
    let conn1 :=
      if hc1 : c1 < adjIdx.usize then
        c1 < cHi1 && (adjIdx.uget c1 (arrayUsizeLtSize hc1)).toUSize == ui
      else false
    let c1' := if conn1 then c1 + 1 else c1
    -- Row 0 update (skipped when `ui == vi`)
    let (ok0, nax0, nay0) :=
      if ui == vi then (true, ax0, ay0)
      else
        let ddx0 := pxv0 - pxu
        let ddy0 := pyv0 - pyu
        let dist2_0 := ddx0 * ddx0 + ddy0 * ddy0
        if dist2_0 > zero then
          let len0 := Float.sqrt dist2_0
          let d0_0 := len0 - ru - rv0
          let (d0, rep0) := if d0_0 > zero then (d0_0, kk / d0_0) else (zero, kk0)
          let f0 := if conn0 then rep0 - d0 * d0 / k * fgetU adjW c0 zero else rep0
          let s0 := f0 * temperature / len0
          (true, ax0 + ddx0 * s0, ay0 + ddy0 * s0)
        else (false, ax0, ay0)
    if !ok0 then fsetU buf 4 one
    else
      -- Row 1 update (skipped when `ui == vi1`)
      let (ok1, nax1, nay1) :=
        if ui == vi1 then (true, ax1, ay1)
        else
          let ddx1 := pxv1 - pxu
          let ddy1 := pyv1 - pyu
          let dist2_1 := ddx1 * ddx1 + ddy1 * ddy1
          if dist2_1 > zero then
            let len1 := Float.sqrt dist2_1
            let d0_1 := len1 - ru - rv1
            let (d1, rep1) := if d0_1 > zero then (d0_1, kk / d0_1) else (zero, kk0)
            let f1 := if conn1 then rep1 - d1 * d1 / k * fgetU adjW c1 zero else rep1
            let s1 := f1 * temperature / len1
            (true, ax1 + ddx1 * s1, ay1 + ddy1 * s1)
          else (false, ax1, ay1)
      if !ok1 then fsetU buf 4 one
      else
        let ui' := ui + 1
        let segHi' := nextSegHi2 adjIdx vi vi1 px.usize c0' cHi0 c1' cHi1 ui'
        scanTwoRowsUnitU px py radii hy hr adjIdx adjW vi vi1 hvi hvi1
          pxv0 pyv0 rv0 pxv1 pyv1 rv1 k kk kk0 temperature zero one c0' cHi0 c1' cHi1 segHi'
          (nextSegHi2_le hvi hvi1 hn) ui' nax0 nay0 nax1 nay1 buf
  else writeChunkBuf2 buf ax0 ay0 ax1 ay1 0 zero one

/-- Checked fallback of `scanForcesU` when array sizes do not match `n` (never reached by `layout`). -/
private partial def scanForcesChecked (px py radii priorities : FloatArray)
    (adjIdx : Array UInt32) (adjW : FloatArray) (cLo cHi n vi : USize)
    (pxv pyv rv k kk kk0 temperature zero : Float) (ui : USize) (ax ay : Float)
    (buf : FloatArray) : ScanResult :=
  if ui >= n then ⟨buf, n, ax, ay⟩
  else if ui == vi then
    scanForcesChecked px py radii priorities adjIdx adjW cLo cHi n vi pxv pyv rv k kk kk0
      temperature zero (ui + 1) ax ay buf
  else
    let pxu := fgetU px ui zero
    let pyu := fgetU py ui zero
    if pxu == pxv && pyu == pyv then ⟨buf, ui, ax, ay⟩
    else
      let ddx := pxv - pxu
      let ddy := pyv - pyu
      let length := Float.sqrt (ddx * ddx + ddy * ddy)
      if length == zero then
        scanForcesChecked px py radii priorities adjIdx adjW cLo cHi n vi pxv pyv rv k kk kk0
          temperature zero (ui + 1) ax ay buf
      else
        let d0 := length - fgetU radii ui zero - rv
        let (d, repulsive) := if d0 > zero then (d0, kk / d0) else (zero, kk0)
        let force := repulsive * fgetU priorities ui zero
        let connection := lookupCsr adjIdx adjW cLo cHi ui zero
        let force := if connection > zero then force - d * d / k * connection else force
        let s := force * temperature / length
        scanForcesChecked px py radii priorities adjIdx adjW cLo cHi n vi pxv pyv rv k kk kk0
          temperature zero (ui + 1) (ax + ddx * s) (ay + ddy * s) buf

/-- The pair loop of `vi` from `ui` on (`check = true`). Dispatches to `scanForcesUnitU` /
`scanForcesU` when all particle arrays have `n` entries. -/
@[inline] private def scanForces (px py radii priorities : FloatArray) (allUnitPriority : Bool)
    (adjIdx : Array UInt32) (adjW : FloatArray) (cLo cHi n vi : USize)
    (pxv pyv rv k kk kk0 temperature zero one : Float) (ui : USize) (ax ay : Float)
    (buf : FloatArray) : ScanResult :=
  if h : py.size = px.size ∧ radii.size = px.size ∧ priorities.size = px.size
      ∧ px.usize = n ∧ vi < px.usize then
    have hvi : vi.toNat ≤ px.size := Nat.le_of_lt (FloatArray.usize_lt_size h.2.2.2.2)
    have hn : px.usize.toNat ≤ px.size := by
      simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
    let ui0 := if ui == vi then ui + 1 else ui
    let c0 := if ui == 0 then cLo else seekCsr adjIdx cLo cHi ui0
    let segHi0 := nextSegHi adjIdx vi px.usize c0 cHi ui0
    if allUnitPriority then
      scanForcesUnitU px py radii priorities h.1 h.2.1 h.2.2.1 adjIdx adjW vi hvi pxv pyv rv k kk kk0
        temperature zero one c0 cHi segHi0 (nextSegHi_le hvi hn) ui0 ax ay buf
    else
      scanForcesU px py radii priorities h.1 h.2.1 h.2.2.1 adjIdx adjW vi hvi pxv pyv rv k kk kk0
        temperature zero one c0 cHi segHi0 (nextSegHi_le hvi hn) ui0 ax ay buf
  else
    scanForcesChecked px py radii priorities adjIdx adjW cLo cHi n vi pxv pyv rv k kk kk0
      temperature zero ui ax ay buf

/-- Result of `forceRows`: the displacement arrays, scratch buffer, and, if a pair at the same
position interrupted the rows, the particle `vi` whose row stopped together with its partial scan. -/
private structure RowsResult where
  dx : FloatArray
  dy : FloatArray
  buf : FloatArray
  /-- The interrupted row (`n` = all rows done). -/
  vi : USize
  stop : USize
  ax : Float
  ay : Float
  deriving Inhabited

/-- Applies the bounded displacements `dx`/`dy` to `px`/`py` in place (`KVector.bound` semantics,
without per-particle `KVector` heap allocations). -/
private partial def applyDisplacementsU (dx dy : FloatArray) (low high : Float)
    (n i : USize) (px py : FloatArray) (zero : Float) : FloatArray × FloatArray :=
  if i >= n then (px, py)
  else
    let vx := fgetU dx i zero
    let vy := fgetU dy i zero
    let bx := if vx < low then low else if vx > high then high else vx
    let by_ := if vy < low then low else if vy > high then high else vy
    applyDisplacementsU dx dy low high n (i + 1)
      (fsetU px i (fgetU px i zero + bx)) (fsetU py i (fgetU py i zero + by_)) zero

/-- The rows `vi, vi + 1, …, n - 1` of the pair loop while no particle shares the position of the
row's particle: the displacement of each `vi` (accumulated from zero, the reset displacement) is
stored in `dx`/`dy`. When `allUnitPriority` holds and two consecutive rows are non-repeated,
dispatches to `scanTwoRowsUnitU` (two rows simultaneously, zero heap allocations); on any
coinciding pair, underflow or NaN, falls back to the exact single-row `scanForces`. -/
private partial def forceRows (px py radii priorities : FloatArray) (allUnitPriority repeats : Bool)
    (adjOff adjIdx : Array UInt32) (adjW : FloatArray) (first : Array USize) (n : USize)
    (k kk kk0 temperature zero one : Float) (vi : USize) (dx dy buf : FloatArray) : RowsResult :=
  if hge : vi >= n then ⟨dx, dy, buf, n, n, zero, zero⟩
  else
    let f0 :=
      if repeats then
        if hf : vi < first.usize then first.uget vi (arrayUsizeLtSize hf) else vi
      else vi
    let vi1 := vi + 1
    -- Two-row fast path: non-repeated pair of rows with unit priorities and matching array sizes.
    if allUnitPriority && f0 == vi then
      if hpair : vi1 < n ∧ py.size = px.size ∧ radii.size = px.size ∧ px.usize = n then
        let f1 :=
          if repeats then
            if hf1 : vi1 < first.usize then first.uget vi1 (arrayUsizeLtSize hf1) else vi1
          else vi1
        if f1 == vi1 then
          have hvi1Lt : vi1 < px.usize := hpair.2.2.2 ▸ hpair.1
          have hvi1 : vi1.toNat ≤ px.size := Nat.le_of_lt (FloatArray.usize_lt_size hvi1Lt)
          have hviLt : vi < px.usize := hpair.2.2.2 ▸ (USize.not_le.mp hge)
          have hvi : vi.toNat ≤ px.size := Nat.le_of_lt (FloatArray.usize_lt_size hviLt)
          have hn : px.usize.toNat ≤ px.size := by
            simp only [FloatArray.usize, Nat.toUSize]; exact Nat.mod_le _ _
          let cLo0 := if hc : vi < adjOff.usize then (adjOff.uget vi (arrayUsizeLtSize hc)).toUSize else 0
          let cHi0 := if hc : vi1 < adjOff.usize then (adjOff.uget vi1 (arrayUsizeLtSize hc)).toUSize else cLo0
          let cLo1 := cHi0
          let cHi1 := if hc : vi + 2 < adjOff.usize then (adjOff.uget (vi + 2) (arrayUsizeLtSize hc)).toUSize else cLo1
          let segHi0 := nextSegHi2 adjIdx vi vi1 px.usize cLo0 cHi0 cLo1 cHi1 0
          let buf' := scanTwoRowsUnitU px py radii hpair.2.1 hpair.2.2.1 adjIdx adjW vi vi1 hvi hvi1
            (fgetU px vi zero) (fgetU py vi zero) (fgetU radii vi zero)
            (fgetU px vi1 zero) (fgetU py vi1 zero) (fgetU radii vi1 zero)
            k kk kk0 temperature zero one cLo0 cHi0 cLo1 cHi1 segHi0 (nextSegHi2_le hvi hvi1 hn)
            0 zero zero zero zero buf
          if fgetU buf' 4 zero == zero then
            let dx1 := fsetU (fsetU dx vi (fgetU buf' 0 zero)) vi1 (fgetU buf' 2 zero)
            let dy1 := fsetU (fsetU dy vi (fgetU buf' 1 zero)) vi1 (fgetU buf' 3 zero)
            forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first n
              k kk kk0 temperature zero one (vi + 2) dx1 dy1 buf'
          else
            -- Rare collision/underflow/NaN in row `vi` or `vi + 1`: fall back to exact 1-row scan
            let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo0 cHi0 n vi
              (fgetU px vi zero) (fgetU py vi zero) (fgetU radii vi zero) k kk kk0 temperature zero one 0
              zero zero buf'
            if r.stop >= n then
              forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first n
                k kk kk0 temperature zero one vi1 (fsetU dx vi r.ax) (fsetU dy vi r.ay) r.buf
            else ⟨dx, dy, r.buf, vi, r.stop, r.ax, r.ay⟩
        else
          let cLo := if hc : vi < adjOff.usize then (adjOff.uget vi (arrayUsizeLtSize hc)).toUSize else 0
          let cHi := if hc : vi1 < adjOff.usize then (adjOff.uget vi1 (arrayUsizeLtSize hc)).toUSize else cLo
          let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo cHi n vi
            (fgetU px vi zero) (fgetU py vi zero) (fgetU radii vi zero) k kk kk0 temperature zero one 0
            zero zero buf
          if r.stop >= n then
            forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first n
              k kk kk0 temperature zero one vi1 (fsetU dx vi r.ax) (fsetU dy vi r.ay) r.buf
          else ⟨dx, dy, r.buf, vi, r.stop, r.ax, r.ay⟩
      else
        let cLo := if hc : vi < adjOff.usize then (adjOff.uget vi (arrayUsizeLtSize hc)).toUSize else 0
        let cHi := if hc : vi1 < adjOff.usize then (adjOff.uget vi1 (arrayUsizeLtSize hc)).toUSize else cLo
        let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo cHi n vi
          (fgetU px vi zero) (fgetU py vi zero) (fgetU radii vi zero) k kk kk0 temperature zero one 0
          zero zero buf
        if r.stop >= n then
          forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first n
            k kk kk0 temperature zero one vi1 (fsetU dx vi r.ax) (fsetU dy vi r.ay) r.buf
        else ⟨dx, dy, r.buf, vi, r.stop, r.ax, r.ay⟩
    else
      -- the displacement belongs to the particle: a repeated entry continues the sum of its first
      -- entry (Java adds to `v.getDisplacement()`, reset after the previous iteration's update)
      let ax0 := if f0 == vi then zero else fgetU dx f0 zero
      let ay0 := if f0 == vi then zero else fgetU dy f0 zero
      let cLo := if hc : vi < adjOff.usize then (adjOff.uget vi (arrayUsizeLtSize hc)).toUSize else 0
      let cHi := if hc : vi1 < adjOff.usize then (adjOff.uget vi1 (arrayUsizeLtSize hc)).toUSize else cLo
      let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo cHi n vi
        (fgetU px vi zero) (fgetU py vi zero) (fgetU radii vi zero) k kk kk0 temperature zero one 0
        ax0 ay0 buf
      if r.stop >= n then
        forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first n
          k kk kk0 temperature zero one vi1 (fsetU dx f0 r.ax) (fsetU dy f0 r.ay) r.buf
      else ⟨dx, dy, r.buf, vi, r.stop, r.ax, r.ay⟩

/-- `FruchtermanReingoldModel::layout(graph, monitor)` (the flat-array version of elk-rs). -/
def layout (monitor : ProgressMonitor) : FM Unit := do
  let _ ← monitor.begin "Component Layout" fl1p0
  let base ← AbstractForceModel.initializeBaseCore false
  let mut st := initializeModel (← get)
  let flat := extractFlat (← get)
  let refresh := needsRefresh (← get)
  let particles := flat.particles
  let n := particles.size
  let nu := n.toUSize
  let radii := flat.radii
  let priorities := flat.priorities
  let allUnitPriority := flat.allUnitPriority
  let adjOff := flat.adjOff
  let adjIdx := flat.adjIdx
  let adjW := flat.adjW
  let ident := ParticleIdentity.ofParticles particles
  let first := ident.first
  let repeats := ident.hasRepeats
  let (px0, py0) := readPositions (← get) particles
  let mut px := px0
  let mut py := py0
  let dispBound := base.dispBound
  let zero : Float := fl0p0
  let one : Float := fl1p0
  let mut random := base.random
  let mut dx := FloatArray.mk (Array.replicate n fl0p0)
  let mut dy := FloatArray.mk (Array.replicate n fl0p0)
  let mut buf := FloatArray.mk #[fl0p0, fl0p0, fl0p0, fl0p0, fl0p0]
  while st.temperature > fl0p0 && !(← monitor.isCanceled) do
    if refresh then
      -- write positions back for the label / bend point refresh
      modify (writePositions · particles px py)
      AbstractForceModel.iterationDone
    st := { st with temperature := st.temperature - st.threshold }
    if refresh then
      -- read them again (bend points and labels may have moved)
      let (px', py') := readPositions (← get) particles
      px := px'
      py := py'
    let k := st.k
    let kk := k * k
    let kk0 := k * k * FR_ZERO_FACTOR
    let temperature := st.temperature
    -- O(n^2) force computation: `forceRows` runs the pair loops up to the next particle at the same
    -- position as the row's particle, which is separated here (monadic: bend points go through the
    -- arena) before the row continues with that pair; every row overwrites its displacement
    let mut vi : USize := 0
    while vi < nu do
      let rows := forceRows px py radii priorities allUnitPriority repeats adjOff adjIdx adjW first nu
        k kk kk0 temperature zero one vi dx dy buf
      dx := rows.dx
      dy := rows.dy
      buf := rows.buf
      if rows.vi >= nu then
        vi := nu
      else
        let v := rows.vi.toNat
        let cLo := (adjOff[v]!).toUSize
        let cHi := (adjOff[v + 1]!).toUSize
        let mut ax := rows.ax
        let mut ay := rows.ay
        let mut stopU := rows.stop
        while stopU < nu do
          let stop := stopU.toNat
          if particles[stop]! == particles[v]! then
            -- another entry of the same particle (Java `u != v` is object identity): no force
            let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo cHi nu rows.vi
              (px.get! v) (py.get! v) (radii.get! v) k kk kk0 temperature zero one (stopU + 1) ax ay buf
            buf := r.buf
            ax := r.ax
            ay := r.ay
            stopU := r.stop
            continue
          if isBend particles[stop]! || isBend particles[v]! then
            -- bend points: edge aware separation through the arena (Java reads the live positions,
            -- so all of them are written back first)
            modify (writePositions · particles px py)
            random ← AbstractForceModel.avoidSamePosition random particles[stop]! particles[v]!
            let pu := (← get).arena.particlePosition particles[stop]!
            let pv := (← get).arena.particlePosition particles[v]!
            px := px.set! stop pu.x
            py := py.set! stop pu.y
            px := px.set! v pv.x
            py := py.set! v pv.y
          else
            -- Java's loop test `pu.x - pv.x == 0 && pu.y - pv.y == 0` (false for equal infinite
            -- coordinates, which the scan's `==` test stops at)
            let mut separated :=
              !(px.get! stop - px.get! v == zero && py.get! stop - py.get! v == zero)
            while !separated do
              let (nu', r1) := wiggle ⟨px.get! stop, py.get! stop⟩ random fl1p0
              let (nv, r2) := wiggle ⟨px.get! v, py.get! v⟩ r1 fl1p0
              random := r2
              px := px.set! stop nu'.x
              py := py.set! stop nu'.y
              px := px.set! v nv.x
              py := py.set! v nv.y
              if !(nu'.x - nv.x == zero && nu'.y - nv.y == zero) then separated := true
          if repeats then
            -- the other entries of a moved particle share its position
            for j in ident.others stop do
              px := px.set! j (px.get! stop)
              py := py.set! j (py.get! stop)
            for j in ident.others v do
              px := px.set! j (px.get! v)
              py := py.set! j (py.get! v)
          -- the separated pair's force is computed without a second same-position test
          let pxv := px.get! v
          let pyv := py.get! v
          let rv := radii.get! v
          let (ax1, ay1) := stepPairNoCheck px py radii priorities adjIdx adjW cLo cHi stopU
            pxv pyv rv k kk kk0 temperature zero ax ay
          let r := scanForces px py radii priorities allUnitPriority adjIdx adjW cLo cHi nu rows.vi
            pxv pyv rv k kk kk0 temperature zero one (stopU + 1) ax1 ay1 buf
          buf := r.buf
          ax := r.ax
          ay := r.ay
          stopU := r.stop
        let f := (first[v]!).toNat
        dx := dx.set! f ax
        dy := dy.set! f ay
        vi := rows.vi + 1
    -- apply the displacements with bounds (unboxed in-place update)
    let (px', py') := applyDisplacementsU dx dy (-dispBound) dispBound nu 0 px py zero
    px := px'
    py := py'
    if repeats then
      -- Java moves a repeated particle at its first entry and resets its displacement, so its later
      -- entries add the zero vector: position `p + bound(d) + 0.0`, shared by all entries
      for grp in ident.groups do
        let f := grp[0]!
        let mut x := px.get! f
        let mut y := py.get! f
        for _ in [1:grp.size] do
          x := x + zero
          y := y + zero
        for j in grp do
          px := px.set! j x
          py := py.set! j y
  -- final write-back of the positions, displacements are reset
  modify fun g =>
    let g := writePositions g particles px py
    { g with arena := particles.foldl (fun a p => a.setParticleDisplacement p {}) g.arena }
  AbstractForceModel.storeRandom random
  monitor.done

end FruchtermanReingoldModel

end Elk.Alg.Force.Model
