import Elk.Alg.Layered.Graph
import Elk.Alg.Layered.Options.LayeredOptions
import Elk.Alg.Layered.P3Order.CrossMinSnapshot
import Elk.Alg.Layered.P3Order.ISweepPortDistributor
import Elk.Alg.Layered.P3Order.Counting.BinaryIndexedTree
import Elk.Alg.Layered.P3Order.Counting.CrossMinUtil
import Elk.Core.Util.Sort
import Elk.Core.Util.Java
/-!
# `org.eclipse.elk.alg.layered.p3order.AbstractBarycenterPortDistributor`

Port ranks and barycenter port distribution (elk-rs `abstract_barycenter_port_distributor.rs`).
The two concrete rank strategies of Java's subclasses (`NodeRelativePortDistributor`,
`LayerTotalPortDistributor`) are selected by `PortRankStrategy`, like in elk-rs.

State: the mutable Rust fields (`port_ranks`, `node_positions`, `port_barycenter`, `n_ports`)
form one `BarycenterPortDistributorState` behind an `IO.Ref`; the scratch fields
(`min_barycenter`, `max_barycenter`, `in_layer_ports`, the partition buffers) are locals.
Ranks and barycenters are indexed by port id (`LPort.id` as assigned by the `IInitializable`s,
or the snapshot's captured id), node positions by `[layer index][node id]`.

Two code paths, as in elk-rs:
- **snapshot path** (a `CrossMinSnapshot` was handed over with `setSnapshot`; the
  `GraphInfoHolder` does this through the barycenter heuristic): ids, port sides, edge
  end points, owner layers and the *port order captured when the snapshot was built* are read
  from the snapshot. In particular `distributePorts` partitions the captured port order.
  Rust's `distribute_ports` takes the snapshot out of `self.snapshot` while it runs, so the
  helpers it calls that test `self.snapshot` run their lock fallbacks: `sort_ports` sorts the
  *current* port order (index tie-break, `sortPortsLock`; `sort_ports_snap`/`sortPortsSnap` is
  unreachable from there) and `deal_with_north_south_ports` reads the live dummy ports.
  Ranks iterate the node's current ports mapped to captured ids.
- **lock path** (no snapshot): everything is read from the live arena; ties keep the current
  port order.
The `PORT_CONSTRAINTS`/`PORT_DUMMY`/`ORIGIN` reads (elk-rs `ArenaSync` or lock) read the arena.
Rust's unreachable snapshot branches of the lock-only helpers (`iterate_ports_snap`, the
snapshot checks in `calculate_in_layer_ports_barycenter_values` and
`position_of_node_port_owner_in_layer`) are not ported.

Numerics are Java's `float`: every operation of the rank computation (`incr`, the start
positions, `northPos -= incr` / `restPos -= incr` / `pos += incr`, the `consumedRank` sum) is one
`f64` operation rounded to `f32` (`f32t`, `nrIncr`, `nrNorthStart`, `nrRestStart`, `ltStart`), which
is the `float` operation (elk-rs computes the ranks in `f64` and rounds only when storing: a node
with two input ports already gets a different second rank); barycenter sums and the in-layer values
use `f32` arithmetic (every operation rounded with `Float.toF32`); the running `minBarycenter`/`maxBarycenter`
are Java's `Math.min`/`Math.max` (`javaMin`/`javaMax`: NaN propagates, `-0.0 < 0.0`; the operands are
`float` values, for which `Math.min(float, float)` gives the same result).
The `ELK_TRACE` timing and port-rank dumps are not reproduced. Port ids beyond `u32` (wrapped
negative ids) never grow the arrays (Rust would abort).

Performance (no Rust counterpart): ranks and barycenters are `FloatArray`s (unboxed), the
snapshot path's loops are tail recursive over the state (whose scratch fields hold the running
min/max barycenter and the in-layer ports, so nothing is allocated per port), `sort_ports`
sorts the port list directly (the index tie-break of the keyed sort is implied by the stable
sort; keys are read once and `keyedStableSort` replays `stableSort`), and a node is only
rewritten when the sorted order or its side cache differs from the current one
(`cachePortSides` would then not change it). In the snapshot path a node without nested graph
(whose port list only this distributor permutes, see `CrossMinSnapshot`) reads its sides, ids,
edge presence and `PORT_CONSTRAINTS` from the snapshot, has its side cache checked only until its
first sorted list was written (`sortedOnce`), and is skipped when nothing was written since its
last idempotent sort (`distributePortsSnap`). The fixed layer's ranks are not recomputed when the
barycenter heuristic just had them computed (`distributePortsWhileSweeping`).
-/
namespace Elk.Alg.Layered.P3Order

open Elk.Graph Elk.Core.Options Elk.Core.Util Elk.Alg.Layered.Graph Elk.Alg.Layered.Options
open Elk.Alg.Layered.P3Order.Counting LayeredM

/-- elk-rs `PortRankStrategy`: the rank computation of the concrete distributor. -/
inductive PortRankStrategy where
  /-- `NodeRelativePortDistributor`: every node consumes rank `1`. -/
  | nodeRelative
  /-- `LayerTotalPortDistributor`: every port consumes rank `1`. -/
  | layerTotal
  deriving BEq, Repr, Inhabited

/-- The mutable fields of `AbstractBarycenterPortDistributor`. -/
structure BarycenterPortDistributorState where
  /-- `port_ranks` (by port id, `f32` values). -/
  portRanks : FloatArray := FloatArray.empty
  /-- `node_positions[layer][node id]`: position of the node in the layer. -/
  nodePositions : Array (Array Nat) := #[]
  /-- `port_barycenter` (by port id, `f32` values). -/
  portBarycenter : FloatArray := FloatArray.empty
  /-- `n_ports`: the next port id handed out by `initAtPortLevel`. -/
  nPorts : Nat := 0
  /-- Scratch of the snapshot port iteration: `min_barycenter`. -/
  minBarycenter : Float := 0.0
  /-- Scratch of the snapshot port iteration: `max_barycenter`. -/
  maxBarycenter : Float := 0.0
  /-- Scratch of the snapshot port iteration: `in_layer_port_ids`. -/
  inLayerPortIds : Array Nat := #[]
  /-- Snapshot path, per flat node without nested graph (Lean only): `1` once a sorted port list was
  written, after which its side cache matches every list the distributor sorts (see `setPortsSnap`). -/
  sortedOnce : ByteArray := ByteArray.empty
  /-- The layer and port type (`portTypeCode`, `0`: none) of the last `calculatePortRanks` call, until
  the next `distributePortsWhileSweeping` (Lean only, see there). -/
  rankedLayer : Array LNodeId := #[]
  rankedType : UInt8 := 0
  deriving Inhabited

namespace BarycenterPortDistributorState

/-- Rust `f32t`: `v as f32 as f64` (Java `float[]` storage). -/
@[inline] def f32t (v : Float) : Float := v.toF32

/-- Java `1.0f / (count + 1)` (`NodeRelativePortDistributor.calculatePortRanks`): the `int` sum
converted to `float`, then a `float` division (one `f64` operation rounded to `f32` is the `float`
operation). -/
@[inline] def nrIncr (count : Nat) : Float := f32t (floatOne / f32t (count.toFloat + floatOne))

/-- Java `rankSum + northInputCount * incr` in `float` (each operation rounded). -/
@[inline] def nrNorthStart (rankSum : Float) (northInputs : Nat) (incr : Float) : Float :=
  f32t (rankSum + f32t (f32t northInputs.toFloat * incr))

/-- Java `rankSum + 1 - incr` in `float`, left to right. -/
@[inline] def nrRestStart (rankSum incr : Float) : Float := f32t (f32t (rankSum + floatOne) - incr)

/-- Java `rankSum + count` with an `int` count, in `float` (`LayerTotalPortDistributor`, and the
`consumedRank +=` of `calculatePortRanks`). -/
@[inline] def ltStart (rankSum : Float) (count : Nat) : Float := f32t (rankSum + f32t count.toFloat)

/-- Rust `x as i32` of a `usize`. -/
@[inline] def toI32 (n : Nat) : Int :=
  -- `n mod 2^32` reinterpreted as two's complement, without `Nat` literals above `2^32` (the C
  -- backend parses those from strings with GMP on every evaluation)
  let m := n.toUInt32
  if m >= 2147483648 then -(((0 : UInt32) - m).toNat : Int) else (m.toNat : Int)

/-- `n` zeros. -/
def zeros (n : Nat) : FloatArray := Id.run do
  let mut arr := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    arr := arr.push floatZero
  return arr

/-- Rust `Vec::resize(n, 0.0)`. -/
def resizeFloats (arr : FloatArray) (n : Nat) : FloatArray := Id.run do
  if n <= arr.size then
    let mut out := FloatArray.emptyWithCapacity n
    for i in [0:n] do
      out := out.push (arr.get! i)
    return out
  else
    let mut arr := arr
    for _ in [0:n - arr.size] do
      arr := arr.push floatZero
    return arr

/-- `ensure_port_capacity(port_id)`: grows both id-indexed arrays to `pid + 1`. -/
def ensurePortCapacity (st : BarycenterPortDistributorState) (pid : Nat) : BarycenterPortDistributorState :=
  if pid >= st.portRanks.size && pid >>> 32 == 0 then
    { st with portRanks := resizeFloats st.portRanks (pid + 1), portBarycenter := resizeFloats st.portBarycenter (pid + 1) }
  else st

/-- `port_ranks[pid] = v` (no-op out of range). -/
@[inline] def setRank (st : BarycenterPortDistributorState) (pid : Nat) (v : Float) : BarycenterPortDistributorState :=
  { st with portRanks := st.portRanks.set! pid v }

/-- `port_ranks.get(pid).unwrap_or(0.0)`. -/
@[inline] def rankOf (st : BarycenterPortDistributorState) (pid : Nat) : Float := st.portRanks.get! pid

/-- `port_barycenter[pid] = v` (no-op out of range). -/
@[inline] def setBarycenter (st : BarycenterPortDistributorState) (pid : Nat) (v : Float) : BarycenterPortDistributorState :=
  { st with portBarycenter := st.portBarycenter.set! pid v }

/-- `port_barycenter.get(pid).unwrap_or(0.0)`. -/
@[inline] def barycenterOf (st : BarycenterPortDistributorState) (pid : Nat) : Float := st.portBarycenter.get! pid

/-- `node_positions.get(layer).and_then(|p| p.get(node)).unwrap_or(node)`. -/
@[inline] def positionIn (st : BarycenterPortDistributorState) (layerIndex nodeIndex : Nat) : Nat :=
  if h : layerIndex < st.nodePositions.size then
    let positions := st.nodePositions[layerIndex]
    if h2 : nodeIndex < positions.size then positions[nodeIndex] else nodeIndex
  else nodeIndex

end BarycenterPortDistributorState

open BarycenterPortDistributorState

/-! ## Port ranks -/

/-! ### Snapshot path

The node's *current* ports mapped to captured ids (`ports.map s.portId` in elk-rs), walked in
place by tail-recursive loops. -/

/-- Whether the captured port has incoming edges with a source (`port_predecessors` non-empty). -/
@[inline] def hasPredecessors (s : CrossMinSnapshot) (pid : Nat) : Bool := s.portFlag pid &&& 1 != 0

/-- Whether the captured port has outgoing edges with a target (`port_successors` non-empty). -/
@[inline] def hasSuccessors (s : CrossMinSnapshot) (pid : Nat) : Bool := s.portFlag pid &&& 2 != 0

/-- Whether the captured port lies on the north side. -/
@[inline] def isNorthPort (s : CrossMinSnapshot) (pid : Nat) : Bool := s.portFlag pid >>> 3 == 1

/-- The largest captured id of `ports[i:]` (at least `acc`). -/
partial def maxPortIdFrom (s : CrossMinSnapshot) (ports : Array LPortId) (i acc : Nat) : Nat :=
  if h : i < ports.size then maxPortIdFrom s ports (i + 1) (max acc (s.portId ports[i])) else acc

/-- Number of ports of `ports[i:]` with predecessors (`north`: only northern ones). -/
partial def countWithPredecessors (s : CrossMinSnapshot) (ports : Array LPortId) (north : Bool) (i acc : Nat) : Nat :=
  if h : i < ports.size then
    let pid := s.portId ports[i]
    let counts := hasPredecessors s pid && (!north || isNorthPort s pid)
    countWithPredecessors s ports north (i + 1) (if counts then acc + 1 else acc)
  else acc

/-- Number of ports of `ports[i:]` with successors. -/
partial def countWithSuccessors (s : CrossMinSnapshot) (ports : Array LPortId) (i acc : Nat) : Nat :=
  if h : i < ports.size then
    countWithSuccessors s ports (i + 1) (if hasSuccessors s (s.portId ports[i]) then acc + 1 else acc)
  else acc

/-- Direct dense `portMap` lookup (`s.portId p` using precomputed `portIdxToPid`, without `- 1`). -/
@[inline] private def densePortIdDirect (portBase : Nat) (portIdxToPid : Array Nat) (p : LPortId) : Nat :=
  if p.idx >= portBase then
    let off := p.idx - portBase
    if h : off < portIdxToPid.size then portIdxToPid[off] else 0
  else 0

/-- Unchecked `USize` dense `portMap` lookup (`s.portId p` using `portIdxToPid`, without `Nat` subtraction). -/
@[inline] private def densePortIdU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (p : LPortId) : Nat :=
  let idx := p.idx
  if hLt : idx < portHi then
    let idxU := idx.toUSize
    if hGe : portBaseU ≤ idxU then
      have hOff : (idxU - portBaseU).toNat < portIdxToPid.size := by
        have hIdxU : idxU.toNat = idx := Nat.mod_eq_of_lt (Nat.lt_trans hLt hPortHi.2)
        have hGeNat : portBaseU.toNat ≤ idxU.toNat := USize.le_iff_toNat_le.mp hGe
        have hSub : (idxU - portBaseU).toNat = idxU.toNat - portBaseU.toNat :=
          USize.toNat_sub_of_le (a := idxU) (b := portBaseU) hGe
        omega
      portIdxToPid.uget (idxU - portBaseU) hOff
    else 0
  else 0

/-- Dense `assignInputRanks` with `USize` loop index, `densePortIdU`, `portFlags.uget`, and `ranks.uset`. -/
private partial def assignInputRanksDenseU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (portFlags : ByteArray) (nPortsU : USize) (hFlags : nPortsU.toNat ≤ portFlags.size)
    (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize)
    (step northPos restPos : Float) (ranks : FloatArray) (hRanks : nPortsU.toNat ≤ ranks.size) : FloatArray :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := densePortIdU portBaseU portHi portIdxToPid hPortHi (ports.uget i hj)
    let pidU := pid.toUSize
    if hp : pidU < nPortsU then
      have hPidF : pidU.toNat < portFlags.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hFlags
      let f := portFlags.uget pidU hPidF
      if f &&& 1 != 0 then
        have hPidR : pidU.toNat < ranks.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hRanks
        if f >>> 3 == 1 then
          let ranks' := ranks.uset pidU (f32t northPos) hPidR
          have hRanks' : nPortsU.toNat ≤ ranks'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hRanks
          assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
            (i + 1) step (f32t (northPos - step)) restPos ranks' hRanks'
        else
          let ranks' := ranks.uset pidU (f32t restPos) hPidR
          have hRanks' : nPortsU.toNat ≤ ranks'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hRanks
          assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
            (i + 1) step northPos (f32t (restPos - step)) ranks' hRanks'
      else
        assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
          (i + 1) step northPos restPos ranks hRanks
    else
      assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
        (i + 1) step northPos restPos ranks hRanks
  else ranks

/-- The input rank assignment of both strategies: northern ports get `northPos` (then
`- step`), the others `restPos` (then `- step`). -/
partial def assignInputRanks (s : CrossMinSnapshot) (ports : Array LPortId) (i : Nat) (step northPos restPos : Float)
    (ranks : FloatArray) : FloatArray :=
  if s.portMap.isDense then
    let hi := ports.size.toUSize
    let iU := i.toUSize
    let portBaseU := s.portMap.base.toUSize
    let portHi := s.portMap.base + s.portIdxToPid.size
    let nPortsU := s.nPorts.toUSize
    if hHi : hi.toNat = ports.size ∧ iU.toNat = i ∧ portBaseU.toNat = s.portMap.base ∧
        portHi < 2 ^ System.Platform.numBits ∧ nPortsU.toNat = s.nPorts ∧
        s.nPorts ≤ s.portFlags.size ∧ s.nPorts ≤ ranks.size then
      assignInputRanksDenseU portBaseU portHi s.portIdxToPid (by constructor <;> omega) s.portFlags nPortsU
        (by omega) ports hi (by omega) iU step northPos restPos ranks (by omega)
    else if h : i < ports.size then
      let pid := s.portId ports[i]
      let f := s.portFlag pid
      if f &&& 1 != 0 then
        if f >>> 3 == 1 then
          assignInputRanks s ports (i + 1) step (f32t (northPos - step)) restPos (ranks.set! pid (f32t northPos))
        else
          assignInputRanks s ports (i + 1) step northPos (f32t (restPos - step)) (ranks.set! pid (f32t restPos))
      else assignInputRanks s ports (i + 1) step northPos restPos ranks
    else ranks
  else if h : i < ports.size then
    let pid := s.portId ports[i]
    let f := s.portFlag pid
    if f &&& 1 != 0 then
      if f >>> 3 == 1 then
        assignInputRanks s ports (i + 1) step (f32t (northPos - step)) restPos (ranks.set! pid (f32t northPos))
      else
        assignInputRanks s ports (i + 1) step northPos (f32t (restPos - step)) (ranks.set! pid (f32t restPos))
    else assignInputRanks s ports (i + 1) step northPos restPos ranks
  else ranks

/-- Dense `assignOutputRanksNodeRelative` with `USize` loop index, `densePortIdU`, and `ranks.uset`. -/
private partial def assignOutputRanksNodeRelativeDenseU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (portFlags : ByteArray) (nPortsU : USize) (hFlags : nPortsU.toNat ≤ portFlags.size)
    (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize)
    (incr pos : Float) (ranks : FloatArray) (hRanks : nPortsU.toNat ≤ ranks.size) : FloatArray :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := densePortIdU portBaseU portHi portIdxToPid hPortHi (ports.uget i hj)
    let pidU := pid.toUSize
    if hp : pidU < nPortsU then
      have hPidF : pidU.toNat < portFlags.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hFlags
      let f := portFlags.uget pidU hPidF
      if f &&& 2 != 0 then
        have hPidR : pidU.toNat < ranks.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hRanks
        let ranks' := ranks.uset pidU (f32t pos) hPidR
        have hRanks' : nPortsU.toNat ≤ ranks'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hRanks
        assignOutputRanksNodeRelativeDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
          (i + 1) incr (f32t (pos + incr)) ranks' hRanks'
      else
        assignOutputRanksNodeRelativeDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
          (i + 1) incr pos ranks hRanks
    else
      assignOutputRanksNodeRelativeDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
        (i + 1) incr pos ranks hRanks
  else ranks

/-- The node-relative output rank assignment: `pos`, then `+ incr`. -/
partial def assignOutputRanksNodeRelative (s : CrossMinSnapshot) (ports : Array LPortId) (i : Nat) (incr pos : Float)
    (ranks : FloatArray) : FloatArray :=
  if s.portMap.isDense then
    let hi := ports.size.toUSize
    let iU := i.toUSize
    let portBaseU := s.portMap.base.toUSize
    let portHi := s.portMap.base + s.portIdxToPid.size
    let nPortsU := s.nPorts.toUSize
    if hHi : hi.toNat = ports.size ∧ iU.toNat = i ∧ portBaseU.toNat = s.portMap.base ∧
        portHi < 2 ^ System.Platform.numBits ∧ nPortsU.toNat = s.nPorts ∧
        s.nPorts ≤ s.portFlags.size ∧ s.nPorts ≤ ranks.size then
      assignOutputRanksNodeRelativeDenseU portBaseU portHi s.portIdxToPid (by constructor <;> omega) s.portFlags nPortsU
        (by omega) ports hi (by omega) iU incr pos ranks (by omega)
    else if h : i < ports.size then
      let pid := s.portId ports[i]
      if hasSuccessors s pid then
        assignOutputRanksNodeRelative s ports (i + 1) incr (f32t (pos + incr)) (ranks.set! pid (f32t pos))
      else assignOutputRanksNodeRelative s ports (i + 1) incr pos ranks
    else ranks
  else if h : i < ports.size then
    let pid := s.portId ports[i]
    if hasSuccessors s pid then
      assignOutputRanksNodeRelative s ports (i + 1) incr (f32t (pos + incr)) (ranks.set! pid (f32t pos))
    else assignOutputRanksNodeRelative s ports (i + 1) incr pos ranks
  else ranks

/-- Dense `assignOutputRanksLayerTotal` with `USize` loop index, `densePortIdU`, and `ranks.uset`. -/
private partial def assignOutputRanksLayerTotalDenseU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (portFlags : ByteArray) (nPortsU : USize) (hFlags : nPortsU.toNat ≤ portFlags.size)
    (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize)
    (rankSum pos : Float) (ranks : FloatArray) (hRanks : nPortsU.toNat ≤ ranks.size) : FloatArray :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := densePortIdU portBaseU portHi portIdxToPid hPortHi (ports.uget i hj)
    let pidU := pid.toUSize
    if hp : pidU < nPortsU then
      have hPidF : pidU.toNat < portFlags.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hFlags
      let f := portFlags.uget pidU hPidF
      if f &&& 2 != 0 then
        let pos := pos + floatOne
        have hPidR : pidU.toNat < ranks.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hp) hRanks
        let ranks' := ranks.uset pidU (f32t (rankSum + pos)) hPidR
        have hRanks' : nPortsU.toNat ≤ ranks'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hRanks
        assignOutputRanksLayerTotalDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
          (i + 1) rankSum pos ranks' hRanks'
      else
        assignOutputRanksLayerTotalDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
          (i + 1) rankSum pos ranks hRanks
    else
      assignOutputRanksLayerTotalDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags ports hi hHi
        (i + 1) rankSum pos ranks hRanks
  else ranks

/-- The layer-total output rank assignment: `rankSum + pos` with `pos` counting from `1`. -/
partial def assignOutputRanksLayerTotal (s : CrossMinSnapshot) (ports : Array LPortId) (i : Nat) (rankSum pos : Float)
    (ranks : FloatArray) : FloatArray :=
  if s.portMap.isDense then
    let hi := ports.size.toUSize
    let iU := i.toUSize
    let portBaseU := s.portMap.base.toUSize
    let portHi := s.portMap.base + s.portIdxToPid.size
    let nPortsU := s.nPorts.toUSize
    if hHi : hi.toNat = ports.size ∧ iU.toNat = i ∧ portBaseU.toNat = s.portMap.base ∧
        portHi < 2 ^ System.Platform.numBits ∧ nPortsU.toNat = s.nPorts ∧
        s.nPorts ≤ s.portFlags.size ∧ s.nPorts ≤ ranks.size then
      assignOutputRanksLayerTotalDenseU portBaseU portHi s.portIdxToPid (by constructor <;> omega) s.portFlags nPortsU
        (by omega) ports hi (by omega) iU rankSum pos ranks (by omega)
    else if h : i < ports.size then
      let pid := s.portId ports[i]
      if hasSuccessors s pid then
        let pos := pos + floatOne
        assignOutputRanksLayerTotal s ports (i + 1) rankSum pos (ranks.set! pid (f32t (rankSum + pos)))
      else assignOutputRanksLayerTotal s ports (i + 1) rankSum pos ranks
    else ranks
  else if h : i < ports.size then
    let pid := s.portId ports[i]
    if hasSuccessors s pid then
      let pos := pos + floatOne
      assignOutputRanksLayerTotal s ports (i + 1) rankSum pos (ranks.set! pid (f32t (rankSum + pos)))
    else assignOutputRanksLayerTotal s ports (i + 1) rankSum pos ranks
  else ranks

/-- The port counts of a node for the rank computation: inputs (ports with predecessors), northern
inputs, outputs (ports with successors) and the largest captured id `+ 1`. -/
structure RankCounts where
  inputs : Nat
  northInputs : Nat
  outputs : Nat
  maxIdPlusOne : Nat

/-- The `RankCounts` of the node's current `ports`. A node without nested graph only ever has its
captured ports (in some order: the distributor sorts them), so its counts are the snapshot's; the
port list of a hierarchical node can be rewritten (`sortPortsByDummyPositionsInLastLayer`), so it is
counted. -/
@[inline] def rankCounts (s : CrossMinSnapshot) (node : LNodeId) (ports : Array LPortId) : RankCounts :=
  let flat1 := s.nodeMap.get node.idx
  let flat := flat1 - 1
  if flat1 != 0 && !s.nodeHasNestedGraph flat && flat < s.nodeMaxPortIds.size then
    { inputs := s.nodeInputCounts[flat]!, northInputs := s.nodeNorthInputCounts[flat]!,
      outputs := s.nodeOutputCounts[flat]!, maxIdPlusOne := s.nodeMaxPortIds[flat]! }
  else
    { inputs := countWithPredecessors s ports false 0 0, northInputs := countWithPredecessors s ports true 0 0,
      outputs := countWithSuccessors s ports 0 0,
      maxIdPlusOne := if h : 0 < ports.size then maxPortIdFrom s ports 1 (s.portId ports[0]) + 1 else 0 }

/-- `ensure_port_capacity` for the largest captured id of the node's ports (Rust `ensure_port_capacity`
of the maximum id). -/
@[inline] def ensureForCounts (k : RankCounts) (st : BarycenterPortDistributorState) : BarycenterPortDistributorState :=
  if k.maxIdPlusOne == 0 then st else st.ensurePortCapacity (k.maxIdPlusOne - 1)

/-- `calculate_port_ranks_node_relative`, snapshot path, on the node's current `ports`: the
updated state (the node consumes rank `1`). -/
@[inline] def ranksNodeRelativeSnap (s : CrossMinSnapshot) (k : RankCounts) (ports : Array LPortId)
    (st : BarycenterPortDistributorState) (rankSum : Float) (portType : PortType) : BarycenterPortDistributorState :=
  let st := ensureForCounts k st
  match portType with
  | .input =>
    if k.inputs == 0 then st
    else
      -- `floatOne` for `1.0` (a literal in a branch is parsed per evaluation, PLAN 7.1 item 17)
      let incr := nrIncr k.inputs
      let ranks := assignInputRanks s ports 0 incr (nrNorthStart rankSum k.northInputs incr) (nrRestStart rankSum incr)
        st.portRanks
      { st with portRanks := ranks }
  | .output =>
    if k.outputs == 0 then st
    else
      let incr := nrIncr k.outputs
      { st with portRanks := assignOutputRanksNodeRelative s ports 0 incr (f32t (rankSum + incr)) st.portRanks }
  | .undefined => st

/-- `calculate_port_ranks_layer_total`, snapshot path, on the node's current `ports`. -/
@[inline] def ranksLayerTotalSnap (s : CrossMinSnapshot) (k : RankCounts) (ports : Array LPortId)
    (st : BarycenterPortDistributorState) (rankSum : Float) (portType : PortType) : BarycenterPortDistributorState :=
  let st := ensureForCounts k st
  match portType with
  | .input =>
    if k.inputs == 0 then st
    else
      let ranks := assignInputRanks s ports 0 floatOne (ltStart rankSum k.northInputs) (ltStart rankSum k.inputs)
        st.portRanks
      { st with portRanks := ranks }
  | .output =>
    if k.outputs == 0 then st
    else { st with portRanks := assignOutputRanksLayerTotal s ports 0 rankSum floatZero st.portRanks }
  | .undefined => st

/-- The rank consumed by a node in the snapshot path (`1` node-relative; layer-total: the
number of input ports with predecessors, resp. output ports with successors). -/
@[inline] def consumedRankOf (strategy : PortRankStrategy) (k : RankCounts) (portType : PortType) : Float :=
  match strategy, portType with
  | .nodeRelative, _ => floatOne
  | .layerTotal, .input => f32t k.inputs.toFloat
  | .layerTotal, .output => f32t k.outputs.toFloat
  | .layerTotal, .undefined => floatZero

/-- `calculate_port_ranks_node_relative`, lock path (live ports, `ports_by_type`). -/
def ranksNodeRelativeLock (a : LGraphArena) (node : LNodeId) (st : BarycenterPortDistributorState)
    (rankSum : Float) (portType : PortType) : BarycenterPortDistributorState × Float := Id.run do
  let ports := (a.node node).ports
  let mut st := st
  match portType with
  | .input =>
    let mut inputCount : Nat := 0
    let mut northInputCount : Nat := 0
    for port in ports do
      let pt := a.port port
      if !pt.incomingEdges.isEmpty then
        inputCount := inputCount + 1
        if pt.side == .north then northInputCount := northInputCount + 1
    if inputCount == 0 then return (st, floatOne)
    let incr := nrIncr inputCount
    let mut northPos := nrNorthStart rankSum northInputCount incr
    let mut restPos := nrRestStart rankSum incr
    for port in a.nodePortsByType node .input do
      let pt := a.port port
      let pid := asUsize pt.id
      st := st.ensurePortCapacity pid
      if pt.side == .north then
        st := st.setRank pid (f32t northPos)
        northPos := f32t (northPos - incr)
      else
        st := st.setRank pid (f32t restPos)
        restPos := f32t (restPos - incr)
    return (st, floatOne)
  | .output =>
    let mut outputCount : Nat := 0
    for port in ports do
      if !(a.port port).outgoingEdges.isEmpty then outputCount := outputCount + 1
    if outputCount == 0 then return (st, floatOne)
    let incr := nrIncr outputCount
    let mut pos := f32t (rankSum + incr)
    for port in a.nodePortsByType node .output do
      let pid := asUsize (a.port port).id
      st := st.ensurePortCapacity pid
      st := st.setRank pid (f32t pos)
      pos := f32t (pos + incr)
    return (st, floatOne)
  | .undefined => return (st, floatOne)

/-- `calculate_port_ranks_layer_total`, lock path. -/
def ranksLayerTotalLock (a : LGraphArena) (node : LNodeId) (st : BarycenterPortDistributorState)
    (rankSum : Float) (portType : PortType) : BarycenterPortDistributorState × Float := Id.run do
  let ports := (a.node node).ports
  let mut st := st
  match portType with
  | .input =>
    let mut inputCount : Nat := 0
    let mut northInputCount : Nat := 0
    for port in ports do
      let pt := a.port port
      if !pt.incomingEdges.isEmpty then
        inputCount := inputCount + 1
        if pt.side == .north then northInputCount := northInputCount + 1
    if inputCount == 0 then return (st, floatZero)
    let mut northPos := ltStart rankSum northInputCount
    let mut restPos := ltStart rankSum inputCount
    for port in a.nodePortsByType node .input do
      let pt := a.port port
      let pid := asUsize pt.id
      st := st.ensurePortCapacity pid
      if pt.side == .north then
        st := st.setRank pid (f32t northPos)
        northPos := f32t (northPos - floatOne)
      else
        st := st.setRank pid (f32t restPos)
        restPos := f32t (restPos - floatOne)
    return (st, f32t inputCount.toFloat)
  | .output =>
    let mut pos : Float := floatZero
    for port in a.nodePortsByType node .output do
      pos := pos + floatOne
      let pid := asUsize (a.port port).id
      st := st.ensurePortCapacity pid
      st := st.setRank pid (f32t (rankSum + pos))
    return (st, f32t pos)
  | .undefined => return (st, floatZero)

/-- `calculate_port_ranks_for_node(node, rank_sum, port_type)`: the updated state and the rank
consumed by the node. -/
def ranksForNode (strategy : PortRankStrategy) (snap : Option CrossMinSnapshot) (a : LGraphArena) (node : LNodeId)
    (st : BarycenterPortDistributorState) (rankSum : Float) (portType : PortType) : BarycenterPortDistributorState × Float :=
  match strategy, snap with
  | .nodeRelative, some s =>
    let ports := (a.node node).ports
    (ranksNodeRelativeSnap s (rankCounts s node ports) ports st rankSum portType, 1.0)
  | .nodeRelative, none => ranksNodeRelativeLock a node st rankSum portType
  | .layerTotal, some s =>
    let ports := (a.node node).ports
    let k := rankCounts s node ports
    (ranksLayerTotalSnap s k ports st rankSum portType, consumedRankOf .layerTotal k portType)
  | .layerTotal, none => ranksLayerTotalLock a node st rankSum portType

/-! ## Barycenter values -/

/-- Rust `port_same_layer(port, node)`: the port's owner lies in the node's layer. -/
def portSameLayer (a : LGraphArena) (port : LPortId) (node : LNodeId) : Bool :=
  match (a.port port).owner with
  | none => false
  | some owner =>
    match (a.node owner).layer, (a.node node).layer with
    | some pl, some nl => pl == nl
    | _, _ => false

/-- `node_positions.get(layer).and_then(|p| p.get(node)).unwrap_or(node)` on the positions table. -/
@[inline] def positionInTable (positions : Array (Array Nat)) (layerIndex nodeIndex : Nat) : Nat :=
  if h : layerIndex < positions.size then
    let row := positions[layerIndex]
    if h2 : nodeIndex < row.size then row[nodeIndex] else nodeIndex
  else nodeIndex

/-- `position_of(node)` on the positions table (snapshot or live ids). -/
def positionOfIn (snap : Option CrossMinSnapshot) (a : LGraphArena) (positions : Array (Array Nat)) (node : LNodeId) : Nat :=
  match snap with
  | some s => positionInTable positions (s.nodeLayerIndex node) (s.nodeId node)
  | none =>
    let layerIndex := match (a.node node).layer with
      | some l => asUsize (a.layer l).id
      | none => 0
    positionInTable positions layerIndex (asUsize (a.node node).id)

/-- `position_of(node)`: `node_positions[layer index][node id]` (snapshot or live ids). -/
def positionOf (snap : Option CrossMinSnapshot) (a : LGraphArena) (st : BarycenterPortDistributorState) (node : LNodeId) : Nat :=
  positionOfIn snap a st.nodePositions node

/-- Whether the dummy port's `ORIGIN` is `port`. -/
@[inline] private def originIs (a : LGraphArena) (dummyPort port : LPortId) : Bool :=
  match (a.port dummyPort).internal.origin with
  | some (.lPort origin) => origin == port
  | _ => false

/-- `deal_with_north_south_ports(absurdly_large_float, port, port_dummy)`: the sort key of a
north/south port from the input/output role of its dummy's ports (on the positions table). -/
def dealWithNorthSouthPortsIn (snap : Option CrossMinSnapshot) (a : LGraphArena) (positions : Array (Array Nat))
    (absurdlyLargeFloat : Float) (port : LPortId) (portDummy : LNodeId) : Float := Id.run do
  let mut input := false
  let mut output := false
  match snap with
  | some s =>
    for dpid in s.nodePorts (s.nodeFlatIndex portDummy) do
      let originMatches := match s.portRefOpt dpid with
        | some dp => originIs a dp port
        | none => false
      if !originMatches then continue
      if !(s.portSuccessors dpid).isEmpty then output := true
      else if !(s.portPredecessors dpid).isEmpty then input := true
  | none =>
    for dp in (a.node portDummy).ports do
      if !originIs a dp port then continue
      let dpt := a.port dp
      if !dpt.outgoingEdges.isEmpty then output := true
      else if !dpt.incomingEdges.isEmpty then input := true
  let side := match snap with
    | some s => s.portSideOf (s.portId port)
    | none => (a.port port).side
  let exclusive := input != output
  if input && exclusive then
    let pos := (positionOfIn snap a positions portDummy).toFloat
    return if side == .north then -pos else absurdlyLargeFloat - pos
  else if output && exclusive then
    return (positionOfIn snap a positions portDummy).toFloat + floatOne
  else if input && output then
    return if side == .north then floatZero else absurdlyLargeFloat / floatTwo
  else
    return floatZero

/-- `deal_with_north_south_ports(absurdly_large_float, port, port_dummy)`. -/
@[inline] def dealWithNorthSouthPorts (snap : Option CrossMinSnapshot) (a : LGraphArena) (st : BarycenterPortDistributorState)
    (absurdlyLargeFloat : Float) (port : LPortId) (portDummy : LNodeId) : Float :=
  dealWithNorthSouthPortsIn snap a st.nodePositions absurdlyLargeFloat port portDummy

/-- The end of the port loop: `sum / degree` (or the north/south sum) is stored and the running
min/max are updated with Java's `Math.min`/`Math.max`. -/
def recordBarycenter (st : BarycenterPortDistributorState) (pid : Nat) (degree : Int) (sum : Float) (northSouth : Bool)
    (minB maxB : Float) : BarycenterPortDistributorState × Float × Float :=
  let st := st.ensurePortCapacity pid
  if degree > 0 then
    let value := f32t (sum / f32t (Float.ofInt degree))
    (st.setBarycenter pid value, javaMin minB value, javaMax maxB value)
  else if northSouth then (st.setBarycenter pid sum, minB, maxB)
  else (st, minB, maxB)

/-- The barycenter of an in-layer port (`calculate_in_layer_ports_*`, `f32` arithmetic):
`none` for ports on the north/south sides. -/
def inLayerValue (side : PortSide) (sum conns nodeIndexInLayer layerSize : Int) (minB maxB : Float) : Option Float :=
  let barycenter := f32t (f32t (Float.ofInt sum) / f32t (Float.ofInt conns))
  let nodeIndexF := f32t (Float.ofInt nodeIndexInLayer)
  let layerSizeF := f32t (Float.ofInt layerSize)
  match side with
  | .east =>
    some (if barycenter < nodeIndexF then f32t (f32t minB - barycenter)
      else f32t (f32t maxB + f32t (layerSizeF - barycenter)))
  | .west =>
    some (if barycenter < nodeIndexF then f32t (f32t maxB + barycenter)
      else f32t (f32t minB - f32t (layerSizeF - barycenter)))
  | _ => none

/-! ### Snapshot path -/

/-- Whether a far end of `targets[i:]` lies in layer `nodeLayer` (Rust `continue 'port_iteration`). -/
partial def anyEndInLayer (s : CrossMinSnapshot) (targets : Array Nat) (nodeLayer i : Nat) : Bool :=
  if h : i < targets.size then
    if s.portOwnerLayer targets[i] == nodeLayer then true else anyEndInLayer s targets nodeLayer (i + 1)
  else false

/-- `f32` sum of the ranks of `targets[i:hi]` (`add`: added, else subtracted). -/
partial def rankSumOf (ranks : FloatArray) (targets : Array Nat) (add : Bool) (i hi : Nat) (sum : Float) : Float :=
  if h : i < hi ∧ i < targets.size then
    let r := f32t (ranks.get! targets[i])
    rankSumOf ranks targets add (i + 1) hi (if add then f32t (sum + r) else f32t (sum - r))
  else sum

/-- `f32` sum of the ranks of `targets[i:hi]` added to `sum` (specialised `rankSumOf` without branch). -/
private partial def rankSumAdd (ranks : FloatArray) (targets : Array Nat) (i hi : Nat) (sum : Float) : Float :=
  if h : i < hi ∧ i < targets.size then
    let r := f32t (ranks.get! targets[i])
    rankSumAdd ranks targets (i + 1) hi (f32t (sum + r))
  else sum

/-- `f32` sum of the ranks of `targets[i:hi]` subtracted from `sum` (specialised `rankSumOf` without branch). -/
private partial def rankSumSub (ranks : FloatArray) (targets : Array Nat) (i hi : Nat) (sum : Float) : Float :=
  if h : i < hi ∧ i < targets.size then
    let r := f32t (ranks.get! targets[i])
    rankSumSub ranks targets (i + 1) hi (f32t (sum - r))
  else sum

/-- Unchecked `USize` `f32` sum of ranks of `targets[i:hi)` added to `sum`. -/
private partial def rankSumAddU (ranks : FloatArray) (targets : Array Nat) (nPortsU : USize)
    (hRanks : nPortsU.toNat ≤ ranks.size) (hi : USize) (hHi : hi.toNat ≤ targets.size) (i : USize)
    (sum : Float) : Float :=
  if h : i < hi then
    have hiT : i.toNat < targets.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let epU := (targets.uget i hiT).toUSize
    let r := if hep : epU < nPortsU then
        f32t (ranks.uget epU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hep) hRanks))
      else f32t (ranks.get! (targets.uget i hiT))
    rankSumAddU ranks targets nPortsU hRanks hi hHi (i + 1) (f32t (sum + r))
  else sum

/-- Unchecked `USize` `f32` sum of ranks of `targets[i:hi)` subtracted from `sum`. -/
private partial def rankSumSubU (ranks : FloatArray) (targets : Array Nat) (nPortsU : USize)
    (hRanks : nPortsU.toNat ≤ ranks.size) (hi : USize) (hHi : hi.toNat ≤ targets.size) (i : USize)
    (sum : Float) : Float :=
  if h : i < hi then
    have hiT : i.toNat < targets.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let epU := (targets.uget i hiT).toUSize
    let r := if hep : epU < nPortsU then
        f32t (ranks.uget epU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hep) hRanks))
      else f32t (ranks.get! (targets.uget i hiT))
    rankSumSubU ranks targets nPortsU hRanks hi hHi (i + 1) (f32t (sum - r))
  else sum

/-- Whether a far end of the captured port `pid` of flat node `flat` lies in layer `nodeLayer`
(`anyEndInLayer` of its successors, then predecessors): the precomputed `portFlags` bit when
`nodeLayer` is the owner's layer, else the loops. -/
@[inline] def portEndInLayer (s : CrossMinSnapshot) (flag : UInt8) (pid flat nodeLayer : Nat) : Bool :=
  if s.portOwnerFlat pid == flat && s.nodeLayerOf flat == nodeLayer then flag &&& 4 != 0
  else anyEndInLayer s (s.portSuccessors pid) nodeLayer 0 || anyEndInLayer s (s.portPredecessors pid) nodeLayer 0

/-- Fast pure EW port barycenter loop over the side-partitioned CSR slice `sidePortIds[i:hi)` when
the node has no in-layer edges (`nodeEndFlags &&& 3 == 0`) and all its ports are owned with
`pid < nPorts ≤ min portSingleEnd.size (min ranks.size bary.size)`: skips `portFlags`, `portOwners`,
`minB`/`maxB`, and `inLayer`, and resolves degree-0/1 ports in unboxed `USize` via `portSingleEnd`. -/
private partial def iterateEWSnapNoInLayerU (sidePortIds portSingleEnd endIds endStart endMid : Array Nat)
    (ranks : FloatArray) (hi : USize) (hHi : hi.toNat ≤ sidePortIds.size) (nPortsU : USize)
    (hSingle : nPortsU.toNat ≤ portSingleEnd.size) (hRanks : nPortsU.toNat ≤ ranks.size)
    (i : USize) (bary : FloatArray) (hBary : nPortsU.toNat ≤ bary.size) : FloatArray :=
  if h : i < hi then
    have hiS : i.toNat < sidePortIds.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := sidePortIds.uget i hiS
    let pidU := pid.toUSize
    if hpid : pidU < nPortsU then
      have hPidS : pidU.toNat < portSingleEnd.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hpid) hSingle
      have hPidB : pidU.toNat < bary.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hpid) hBary
      let codeU := (portSingleEnd.uget pidU hPidS).toUSize
      if codeU >= 2 then
        let epU := codeU >>> 2
        let r := if hep : epU < nPortsU then
            ranks.uget epU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hep) hRanks)
          else ranks.get! epU.toNat
        let value :=
          if codeU &&& 1 == 0 then f32t (floatZero + f32t r)
          else f32t (floatZero - f32t r)
        let bary' := bary.uset pidU value hPidB
        have hBary' : nPortsU.toNat ≤ bary'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hBary
        iterateEWSnapNoInLayerU sidePortIds portSingleEnd endIds endStart endMid ranks hi hHi nPortsU hSingle hRanks (i + 1) bary' hBary'
      else if codeU == 0 then
        iterateEWSnapNoInLayerU sidePortIds portSingleEnd endIds endStart endMid ranks hi hHi nPortsU hSingle hRanks (i + 1) bary hBary
      else
        let (lo, mid, hiE) :=
          if hm : pid < endMid.size then (endStart[pid]!, endMid[pid], endStart[pid + 1]!)
          else (0, 0, 0)
        let degree := hiE - lo
        if degree > 0 then
          let midU := mid.toUSize
          let hiEU := hiE.toUSize
          let s1 :=
            if mid < hiE then
              if hE : hiEU.toNat = hiE ∧ midU.toNat = mid ∧ hiE ≤ endIds.size then
                rankSumAddU ranks endIds nPortsU hRanks hiEU (by omega) midU floatZero
              else rankSumAdd ranks endIds mid hiE floatZero
            else floatZero
          let sum :=
            if lo < mid then
              let loU := lo.toUSize
              if hM : midU.toNat = mid ∧ loU.toNat = lo ∧ mid ≤ endIds.size then
                rankSumSubU ranks endIds nPortsU hRanks midU (by omega) loU s1
              else rankSumSub ranks endIds lo mid s1
            else s1
          let value := f32t (sum / f32t degree.toUInt64.toFloat)
          let bary' := bary.uset pidU value hPidB
          have hBary' : nPortsU.toNat ≤ bary'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hBary
          iterateEWSnapNoInLayerU sidePortIds portSingleEnd endIds endStart endMid ranks hi hHi nPortsU hSingle hRanks (i + 1) bary' hBary'
        else
          iterateEWSnapNoInLayerU sidePortIds portSingleEnd endIds endStart endMid ranks hi hHi nPortsU hSingle hRanks (i + 1) bary hBary
    else
      iterateEWSnapNoInLayerU sidePortIds portSingleEnd endIds endStart endMid ranks hi hHi nPortsU hSingle hRanks (i + 1) bary hBary
  else bary

/-- Specialised east/west port loop of `distributePortsForSideSnap` over the side-partitioned CSR
slice `sidePortIds[i:hi)` (used when the node may have in-layer edges). -/
private partial def iterateEWSnapLoop (s : CrossMinSnapshot) (portFlags : ByteArray)
    (portSingleEnd endIds endStart endMid portOwners sidePortIds : Array Nat) (flat nodeLayer nPorts : Nat)
    (i hi : Nat) (ranks bary : FloatArray) (minB maxB : Float) (inLayer : Array Nat)
    (shell : BarycenterPortDistributorState) : BarycenterPortDistributorState :=
  if h : i < hi ∧ i < sidePortIds.size then
    let pid := sidePortIds[i]
    let flag := if hf : pid < portFlags.size then portFlags[pid] else 0
    let isInLayer :=
      if ho : pid < portOwners.size then
        if portOwners[pid] == flat then flag &&& 4 != 0
        else portEndInLayer s flag pid flat nodeLayer
      else portEndInLayer s flag pid flat nodeLayer
    if isInLayer then
      iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
        (i + 1) hi ranks bary minB maxB (inLayer.push pid) shell
    else if pid < nPorts then
      let code := if hc : pid < portSingleEnd.size then portSingleEnd[pid] else 1
      if code >= 2 then
        let ep := code >>> 2
        let value :=
          if code &&& 1 == 0 then f32t (floatZero + f32t (ranks.get! ep))
          else f32t (floatZero - f32t (ranks.get! ep))
        iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
          (i + 1) hi ranks (bary.set! pid value) (javaMin minB value) (javaMax maxB value) inLayer shell
      else if code == 0 then
        iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
          (i + 1) hi ranks bary minB maxB inLayer shell
      else
        let (lo, mid, hiE) :=
          if hm : pid < endMid.size then (endStart[pid]!, endMid[pid], endStart[pid + 1]!)
          else (0, 0, 0)
        let degree := hiE - lo
        if degree > 0 then
          let s1 := if mid < hiE then rankSumAdd ranks endIds mid hiE floatZero else floatZero
          let sum := if lo < mid then rankSumSub ranks endIds lo mid s1 else s1
          let value := f32t (sum / f32t degree.toUInt64.toFloat)
          iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
            (i + 1) hi ranks (bary.set! pid value) (javaMin minB value) (javaMax maxB value) inLayer shell
        else
          iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
            (i + 1) hi ranks bary minB maxB inLayer shell
    else
      let (lo, mid, hiE) :=
        if hm : pid < endMid.size then (endStart[pid]!, endMid[pid], endStart[pid + 1]!)
        else (0, 0, 0)
      let degree := hiE - lo
      let grow := pid >= ranks.size && pid >>> 32 == 0
      let s1 := if mid < hiE then rankSumAdd ranks endIds mid hiE floatZero else floatZero
      let sum := if lo < mid then rankSumSub ranks endIds lo mid s1 else s1
      let ranks := if grow then resizeFloats ranks (pid + 1) else ranks
      let bary := if grow then resizeFloats bary (pid + 1) else bary
      if degree > 0 then
        let value := f32t (sum / f32t degree.toUInt64.toFloat)
        iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
          (i + 1) hi ranks (bary.set! pid value) (javaMin minB value) (javaMax maxB value) inLayer shell
      else
        iterateEWSnapLoop s portFlags portSingleEnd endIds endStart endMid portOwners sidePortIds flat nodeLayer nPorts
          (i + 1) hi ranks bary minB maxB inLayer shell
  else { shell with portRanks := ranks, portBarycenter := bary, minBarycenter := minB, maxBarycenter := maxB,
                    inLayerPortIds := inLayer }

/-- The port loop of `distribute_ports_for_iter_snap` over the captured ports `pids[i:]` of flat
node `flat` on the side with code `side`: barycenters (`bary`), the running min/max barycenter
and the in-layer ports. The state is split into its fields so that nothing is allocated per port;
`ranks` and `bary` are only resized together (`ensure_port_capacity`, which does not happen for
the captured ids of the graph). Sides and edge presence come from `portFlags`. -/
partial def iteratePortsSnapLoop (s : CrossMinSnapshot) (a : LGraphArena) (pids : Array Nat) (side : UInt8) (flat : Nat)
    (absurdlyLargeFloat : Float) (nodeLayer : Nat) (positions : Array (Array Nat)) (i : Nat)
    (ranks bary : FloatArray) (minB maxB : Float) (inLayer : Array Nat) (shell : BarycenterPortDistributorState) :
    BarycenterPortDistributorState :=
  if h : i < pids.size then
    let pid := pids[i]
    let flag := s.portFlag pid
    let pside := flag >>> 3
    if pside != side then
      iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks bary minB maxB inLayer shell
    else
      -- the far ends: predecessors `endIds[lo:mid]`, successors `endIds[mid:hi]`
      let lo := s.endLo pid
      let mid := s.endSplit pid
      let hi := s.endHi pid
      -- `ensure_port_capacity(pid)` (only when a barycenter is recorded below)
      let grow := pid >= ranks.size && pid >>> 32 == 0
      let degree := hi - lo
      if pside == 1 || pside == 3 then
        -- north/south: skipped without a dummy, else the dummy's value
        match s.portRefOpt pid with
        | none => iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks bary minB maxB inLayer shell
        | some portRef =>
          match (a.port portRef).internal.portDummy with
          | none =>
            iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks bary minB maxB inLayer shell
          | some dummy =>
            -- Rust: `self.snapshot` is taken while distributing, so the lock path runs
            let sum := f32t (floatZero + f32t (dealWithNorthSouthPortsIn none a positions absurdlyLargeFloat portRef dummy))
            let ranks := if grow then resizeFloats ranks (pid + 1) else ranks
            let bary := if grow then resizeFloats bary (pid + 1) else bary
            if degree > 0 then
              let value := f32t (sum / f32t degree.toUInt64.toFloat)
              iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks (bary.set! pid value)
                (javaMin minB value) (javaMax maxB value) inLayer shell
            else
              iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks (bary.set! pid sum)
                minB maxB inLayer shell
      else if portEndInLayer s flag pid flat nodeLayer then
        -- in-layer port: collected
        iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks bary minB maxB
          (inLayer.push pid) shell
      else
        let ends := s.endIds
        let sum := rankSumOf ranks ends false lo mid (rankSumOf ranks ends true mid hi floatZero)
        let ranks := if grow then resizeFloats ranks (pid + 1) else ranks
        let bary := if grow then resizeFloats bary (pid + 1) else bary
        if degree > 0 then
          let value := f32t (sum / f32t degree.toUInt64.toFloat)
          iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks (bary.set! pid value)
            (javaMin minB value) (javaMax maxB value) inLayer shell
        else
          iteratePortsSnapLoop s a pids side flat absurdlyLargeFloat nodeLayer positions (i + 1) ranks bary minB maxB inLayer shell
  else { shell with portRanks := ranks, portBarycenter := bary, minBarycenter := minB, maxBarycenter := maxB,
                    inLayerPortIds := inLayer }

/-- `calculate_in_layer_ports_snap(node, node_id, layer_index, layer_size)`. -/
def inLayerPortsSnap (s : CrossMinSnapshot) (st : BarycenterPortDistributorState) (node : LNodeId) (nodeId : Int)
    (layerIndex layerSize : Nat) (pids : Array Nat) (minB maxB : Float) : BarycenterPortDistributorState := Id.run do
  let nodeIdUsize : Nat := if nodeId < 0 then 0 else nodeId.toNat
  let nodeIndexInLayer : Int := toI32 (st.positionIn layerIndex nodeIdUsize) + 1
  let layerSizeI : Int := toI32 layerSize + 1
  let nodeFlat := s.nodeFlatIndex node
  let nodeLayer := s.nodeLayerOf nodeFlat
  let mut st := st
  for pid in pids do
    let mut sum : Int := 0
    let mut inLayerConnections : Int := 0
    for connected in s.portPredecessors pid ++ s.portSuccessors pid do
      if s.portOwnerLayer connected == nodeLayer then
        if s.portOwnerFlat connected == nodeFlat then
          sum := sum + nodeIndexInLayer
        else
          let connectedNid := s.nodeGraphIdOf (s.portOwnerFlat connected)
          sum := sum + (toI32 (st.positionIn layerIndex connectedNid) + 1)
        inLayerConnections := inLayerConnections + 1
    if inLayerConnections == 0 then continue
    st := st.ensurePortCapacity pid
    if let some v := inLayerValue (s.portSideOf pid) sum inLayerConnections nodeIndexInLayer layerSizeI minB maxB then
      st := st.setBarycenter pid v
  return st

/-- `distribute_ports_for_iter_snap(node, port_ids, node_id, layer_index, layer_size)` for the
captured ports `portIds` on `side` (Rust partitions them into a buffer first; without such ports
nothing changes). -/
def distributePortsForSideSnap (s : CrossMinSnapshot) (a : LGraphArena) (st : BarycenterPortDistributorState)
    (node : LNodeId) (flat : Nat) (portIds : Array Nat) (side : PortSide) (nodeId : Int) (layerIndex layerSize : Nat) :
    BarycenterPortDistributorState :=
  if s.nodeSideMask flat &&& sideBit side == 0 then st
  else
    let sc := sideCode side
    let nodeLayer := s.nodeLayerIndex node
    let slot := flat * 5 + sc.toNat
    if hSlot : sc != 1 ∧ sc != 3 ∧ slot + 1 < s.nodeSidePortStart.size ∧ s.nodeLayerOf flat == nodeLayer then
      let lo := s.nodeSidePortStart[slot]'(by omega)
      let hi := s.nodeSidePortStart[slot + 1]'(hSlot.2.2.1)
      let nPortsU := s.nPorts.toUSize
      if hFast : s.nodeEndFlag flat &&& 11 == 8 ∧ nPortsU.toNat = s.nPorts ∧
          s.nPorts ≤ s.portSingleEnd.size ∧ s.nPorts ≤ st.portRanks.size ∧ s.nPorts ≤ st.portBarycenter.size ∧
          hi.toUSize.toNat = hi ∧ hi ≤ s.nodeSidePortIds.size then
        let ranks := st.portRanks
        let bary := st.portBarycenter
        let shell := { st with portBarycenter := FloatArray.empty }
        let bary' := iterateEWSnapNoInLayerU s.nodeSidePortIds s.portSingleEnd s.endIds s.endStart s.endMid
          ranks hi.toUSize (by omega) nPortsU (by omega) (by dsimp [ranks]; omega) lo.toUSize bary (by dsimp [bary]; omega)
        { shell with portBarycenter := bary' }
      else if s.nPorts ≤ st.portRanks.size && s.nPorts ≤ st.portBarycenter.size then
        let ranks := st.portRanks
        let bary := st.portBarycenter
        let shell := { st with portRanks := FloatArray.empty, portBarycenter := FloatArray.empty }
        let st := iterateEWSnapLoop s s.portFlags s.portSingleEnd s.endIds s.endStart s.endMid s.portOwners
          s.nodeSidePortIds flat nodeLayer s.nPorts lo hi ranks bary floatZero floatZero #[] shell
        if st.inLayerPortIds.isEmpty then st
        else
          let inLayer := st.inLayerPortIds
          let minB := st.minBarycenter
          let maxB := st.maxBarycenter
          inLayerPortsSnap s { st with inLayerPortIds := #[] } node nodeId layerIndex layerSize inLayer minB maxB
      else
        let ranks := st.portRanks
        let bary := st.portBarycenter
        let shell := { st with portRanks := FloatArray.empty, portBarycenter := FloatArray.empty }
        let st := iteratePortsSnapLoop s a portIds sc flat (f32t (2 * layerSize + 1).toFloat)
          nodeLayer shell.nodePositions 0 ranks bary floatZero floatZero #[] shell
        if st.inLayerPortIds.isEmpty then st
        else
          let inLayer := st.inLayerPortIds
          let minB := st.minBarycenter
          let maxB := st.maxBarycenter
          inLayerPortsSnap s { st with inLayerPortIds := #[] } node nodeId layerIndex layerSize inLayer minB maxB
    else
      let ranks := st.portRanks
      let bary := st.portBarycenter
      let shell := { st with portRanks := FloatArray.empty, portBarycenter := FloatArray.empty }
      let st := iteratePortsSnapLoop s a portIds sc flat (f32t (2 * layerSize + 1).toFloat)
        nodeLayer shell.nodePositions 0 ranks bary floatZero floatZero #[] shell
      if st.inLayerPortIds.isEmpty then st
      else
        let inLayer := st.inLayerPortIds
        let minB := st.minBarycenter
        let maxB := st.maxBarycenter
        inLayerPortsSnap s { st with inLayerPortIds := #[] } node nodeId layerIndex layerSize inLayer minB maxB

/-- Java's `sortPorts` comparator on two barycenters of the same side: `0` (no barycenter, also
`-0.0`) first, then `Float.compare` (NaN largest; elk-rs `partial_cmp`, NaN equal). -/
def compareBarycenters (b1 b2 : Float) : Ordering :=
  if b1 == floatZero && b2 == floatZero then .eq
  else if b1 == floatZero then .lt
  else if b2 == floatZero then .gt
  else Float.compareJava b1 b2

/-- `sort_ports_snap(node)`: the *captured* port order stably sorted by (side, barycenter).
Unreachable in elk-rs (`sort_ports` only reaches it while `self.snapshot` is set, but its only
caller with a snapshot, `distribute_ports`, has taken the snapshot out); kept for reference. -/
def sortPortsSnap (s : CrossMinSnapshot) (st : BarycenterPortDistributorState) (node : LNodeId) : Array LPortId :=
  let pids := s.nodePorts (s.nodeFlatIndex node)
  let sorted := stableSort pids fun x y =>
    let sx := s.portSideOf x
    let sy := s.portSideOf y
    if sx != sy then compare (ElkEnum.ordinal sx) (ElkEnum.ordinal sy)
    else compareBarycenters (st.barycenterOf x) (st.barycenterOf y)
  sorted.filterMap s.portRefOpt

/-! ### Lock path -/

/-- Like `connectedRankSumSnap` on the live edges (edges without a far end are skipped). -/
def connectedRankSumLock (a : LGraphArena) (st : BarycenterPortDistributorState) (port : LPortId) (node : LNodeId) :
    Option Float := Id.run do
  let mut sum : Float := floatZero
  let pt := a.port port
  for e in pt.outgoingEdges do
    let some connected := (a.edge e).target | continue
    if portSameLayer a connected node then return none
    sum := f32t (sum + f32t (st.rankOf (asUsize (a.port connected).id)))
  for e in pt.incomingEdges do
    let some connected := (a.edge e).source | continue
    if portSameLayer a connected node then return none
    sum := f32t (sum - f32t (st.rankOf (asUsize (a.port connected).id)))
  return some sum

/-- Rust `layer_size(node)`: node count of the node's layer (`0` without a layer). -/
def layerSizeOf (a : LGraphArena) (node : LNodeId) : Nat :=
  match (a.node node).layer with
  | some l => (a.layer l).nodes.size
  | none => 0

/-- `iterate_ports_lock` (via `iterate_ports_and_collect_in_layer_ports`). -/
def iteratePortsLock (a : LGraphArena) (st : BarycenterPortDistributorState) (node : LNodeId) (ports : Array LPortId) :
    BarycenterPortDistributorState × Array LPortId × Float × Float := Id.run do
  let absurdlyLargeFloat := f32t (2 * layerSizeOf a node + 1).toFloat
  let mut st := st
  let mut inLayer : Array LPortId := #[]
  let mut minB : Float := floatZero
  let mut maxB : Float := floatZero
  for port in ports do
    let pt := a.port port
    let pid := asUsize pt.id
    let northSouth := pt.side == .north || pt.side == .south
    let mut sum : Float := floatZero
    if northSouth then
      let some dummy := pt.internal.portDummy | continue
      sum := f32t (sum + f32t (dealWithNorthSouthPorts none a st absurdlyLargeFloat port dummy))
    else
      match connectedRankSumLock a st port node with
      | none =>
        inLayer := inLayer.push port
        continue
      | some v => sum := v
    (st, minB, maxB) := recordBarycenter st pid pt.degree sum northSouth minB maxB
  return (st, inLayer, minB, maxB)

/-- Rust `position_of_node_port_owner_in_layer(port, layer_index)` (live ids; `0` without owner). -/
def positionOfPortOwnerInLayer (a : LGraphArena) (st : BarycenterPortDistributorState) (port : LPortId) (layerIndex : Nat) : Nat :=
  match (a.port port).owner with
  | some owner => st.positionIn layerIndex (asUsize (a.node owner).id)
  | none => 0

/-- `calculate_in_layer_ports_barycenter_values(node, node_id, layer_index, layer_size)`. -/
def inLayerPortsLock (a : LGraphArena) (st : BarycenterPortDistributorState) (node : LNodeId) (nodeId : Int)
    (layerIndex layerSize : Nat) (ports : Array LPortId) (minB maxB : Float) : BarycenterPortDistributorState := Id.run do
  let nodeIdUsize : Nat := if nodeId < 0 then 0 else nodeId.toNat
  let nodeIndexInLayer : Int := toI32 (st.positionIn layerIndex nodeIdUsize) + 1
  let layerSizeI : Int := toI32 layerSize + 1
  let mut st := st
  for port in ports do
    let mut sum : Int := 0
    let mut inLayerConnections : Int := 0
    for connected in a.portConnectedPorts port do
      if portSameLayer a connected node then
        if (a.port connected).owner == some node then
          sum := sum + nodeIndexInLayer
        else
          sum := sum + (toI32 (positionOfPortOwnerInLayer a st connected layerIndex) + 1)
        inLayerConnections := inLayerConnections + 1
    if inLayerConnections == 0 then continue
    let pt := a.port port
    let pid := asUsize pt.id
    st := st.ensurePortCapacity pid
    if let some v := inLayerValue pt.side sum inLayerConnections nodeIndexInLayer layerSizeI minB maxB then
      st := st.setBarycenter pid v
  return st

/-- `distribute_ports_for_iter(node, ports, node_id, layer_index, layer_size)`. -/
def distributePortsForIterLock (a : LGraphArena) (st : BarycenterPortDistributorState) (node : LNodeId)
    (ports : Array LPortId) (nodeId : Int) (layerIndex layerSize : Nat) : BarycenterPortDistributorState :=
  let (st, inLayer, minB, maxB) := iteratePortsLock a st node ports
  if inLayer.isEmpty then st else inLayerPortsLock a st node nodeId layerIndex layerSize inLayer minB maxB

/-- The `sort_ports` comparator: by side, then `compareBarycenters` of the ports' barycenters. -/
@[inline] def comparePortsBySideAndBarycenter (a : LGraphArena) (bary : FloatArray) (p q : LPortId) : Ordering :=
  let pt := a.port p
  let qt := a.port q
  let s1 := sideCode pt.side
  let s2 := sideCode qt.side
  if s1 != s2 then compare s1 s2
  else compareBarycenters (bary.get! (asUsize pt.id)) (bary.get! (asUsize qt.id))

/-- `compareBarycenters b1 b2 == .gt` without building an `Ordering` (non-zero values: `b1 > b2`, or a
NaN `b1` and a number `b2`). -/
@[inline] def baryGreater (b1 b2 : Float) : Bool :=
  if b1 == floatZero then false else if b2 == floatZero then true
  else b1 > b2 || (b1 != b1 && b2 == b2)

/-- `baryGreater b1 b2` assuming neither `b1` nor `b2` is NaN. -/
@[inline] private def baryGreaterNoNaN (b1 b2 : Float) : Bool :=
  if b1 == floatZero then false else if b2 == floatZero then true else b1 > b2

/-- `comparePortsBySideAndBarycenter y x == .gt` on the keys (side code, barycenter) of `y` and `x`. -/
@[inline] def portKeyGreater (sy : UInt8) (by' : Float) (sx : UInt8) (bx : Float) : Bool :=
  if sy != sx then sy > sx else baryGreater by' bx

/-- The side code of a port: the captured one (`portFlags`) with `useSnap` (a node without nested
graph, whose ports keep their sides while the snapshot is used), else the live one. -/
@[inline] def keySide (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (p : LPortId) : UInt8 :=
  if useSnap then s.portFlag (s.portId p) >>> 3 else sideCode (a.port p).side

/-- The barycenter index of a port (`LPort.id as usize`): the captured id with `useSnap` (equal to the
live one, see `keySide`), else the live one. -/
@[inline] def keyIndex (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (p : LPortId) : Nat :=
  if useSnap then s.portId p else asUsize (a.port p).id

/-- Whether no two neighbours of `ports[i:]` are in the wrong order (`comparePortsBySideAndBarycenter`
of a port and its successor is not `.gt`; with `noNaN`, also no NaN barycenter), given the side code
and barycenter of `ports[i - 1]`. -/
partial def portsSortedFrom (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (bary : FloatArray)
    (ports : Array LPortId) (noNaN : Bool) (i : Nat) (prevSide : UInt8) (prevBary : Float) : Bool :=
  if h : i < ports.size then
    let p := ports[i]
    let side := keySide a s useSnap p
    let b := bary.get! (keyIndex a s useSnap p)
    if noNaN && b != b then false
    else if portKeyGreater prevSide prevBary side b then false
    else portsSortedFrom a s useSnap bary ports noNaN (i + 1) side b
  else true

/-- Dense-snapshot sortedness check over `ports[i:hi)` with `USize` index and `portIdxToPid`:
returns `2` if sorted with no NaN barycenters, `1` if sorted with at least one NaN (only when
`!noNaN`), or `0` if unsorted (or NaN when `noNaN`). -/
private partial def portsSortedSnapDenseStatusU (portBase : Nat) (portIdxToPid : Array Nat) (portFlags : ByteArray)
    (bary : FloatArray) (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (noNaN : Bool)
    (i : USize) (prevSide : UInt8) (prevBary : Float) (sawNaN : Bool) : UInt8 :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := densePortIdDirect portBase portIdxToPid (ports.uget i hj)
    let side := (if hf : pid < portFlags.size then portFlags[pid] else 0) >>> 3
    let b := if hb : pid < bary.size then
        bary.uget pid.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le pid (2 ^ System.Platform.numBits)) hb)
      else floatZero
    if b != b then
      if noNaN then 0
      else if portKeyGreater prevSide prevBary side b then 0
      else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi hHi noNaN (i + 1) side b true
    else if sawNaN then
      if portKeyGreater prevSide prevBary side b then 0
      else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi hHi noNaN (i + 1) side b true
    else if prevSide != side then
      if prevSide > side then 0
      else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi hHi noNaN (i + 1) side b false
    else if baryGreaterNoNaN prevBary b then 0
    else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi hHi noNaN (i + 1) side b false
  else if sawNaN then 1 else 2

/-- Dense-snapshot status of `ports`: `2` sorted without NaN, `1` sorted with NaN, `0` unsorted. -/
private def portsSortedSnapStatus (a : LGraphArena) (s : CrossMinSnapshot) (bary : FloatArray)
    (ports : Array LPortId) (noNaN : Bool) : UInt8 :=
  if h : 0 < ports.size then
    let hi := ports.size.toUSize
    if hHi : s.portMap.isDense ∧ hi.toNat = ports.size then
      let portBase := s.portMap.base
      let portIdxToPid := s.portIdxToPid
      let portFlags := s.portFlags
      let pid := densePortIdDirect portBase portIdxToPid ports[0]
      let b := if hb : pid < bary.size then
          bary.uget pid.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le pid (2 ^ System.Platform.numBits)) hb)
        else floatZero
      let side := (if hf : pid < portFlags.size then portFlags[pid] else 0) >>> 3
      if b != b then
        if noNaN then 0
        else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi (by omega) noNaN 1 side b true
      else portsSortedSnapDenseStatusU portBase portIdxToPid portFlags bary ports hi (by omega) noNaN 1 side b false
    else
      let p := ports[0]
      let b := bary.get! (keyIndex a s true p)
      if noNaN && b != b then 0
      else if portsSortedFrom a s true bary ports noNaN 1 (keySide a s true p) b then 1 else 0
  else 2

/-- Whether `ports` is already ordered (see `portsSortedFrom`). Without NaN the comparator is a
total preorder, so every stable sort returns such a list unchanged; an insertion sort (which only
compares neighbours of the sorted prefix) does so even with NaN barycenters. -/
def portsSorted (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (bary : FloatArray) (ports : Array LPortId)
    (noNaN : Bool) : Bool :=
  if useSnap then portsSortedSnapStatus a s bary ports noNaN != 0
  else if h : 0 < ports.size then
    let p := ports[0]
    let b := bary.get! (keyIndex a s false p)
    if noNaN && b != b then false else portsSortedFrom a s false bary ports noNaN 1 (keySide a s false p) b
  else true

/-- Dense-snapshot `portKeys` with `USize` index and `portIdxToPid`, also tracking whether any
barycenter is NaN. -/
private partial def portKeysSnapDenseU (portBase : Nat) (portIdxToPid : Array Nat) (portFlags : ByteArray)
    (bary : FloatArray) (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize)
    (sides : ByteArray) (barys : FloatArray) (hasNaN : Bool) : ByteArray × FloatArray × Bool :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pid := densePortIdDirect portBase portIdxToPid (ports.uget i hj)
    let side := (if hf : pid < portFlags.size then portFlags[pid] else 0) >>> 3
    let b := if hb : pid < bary.size then
        bary.uget pid.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le pid (2 ^ System.Platform.numBits)) hb)
      else floatZero
    portKeysSnapDenseU portBase portIdxToPid portFlags bary ports hi hHi (i + 1)
      (sides.push side) (barys.push b) (hasNaN || b != b)
  else (sides, barys, hasNaN)

/-- The keys (side code, barycenter) of `ports[i:]`. -/
partial def portKeys (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (bary : FloatArray) (ports : Array LPortId)
    (i : Nat) (sides : ByteArray) (barys : FloatArray) : ByteArray × FloatArray :=
  let hi := ports.size.toUSize
  let iU := i.toUSize
  if hHi : useSnap ∧ s.portMap.isDense ∧ hi.toNat = ports.size ∧ iU.toNat = i then
    let (sides', barys', _) := portKeysSnapDenseU s.portMap.base s.portIdxToPid s.portFlags bary ports hi (by omega) iU sides barys false
    (sides', barys')
  else if h : i < ports.size then
    let p := ports[i]
    portKeys a s useSnap bary ports (i + 1) (sides.push (keySide a s useSnap p)) (barys.push (bary.get! (keyIndex a s useSnap p)))
  else (sides, barys)

/-- The sorted list of `sortPortsWith`, or `none` when the current list `ports` is returned as it is. -/
def sortPortsChanged? (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (bary : FloatArray)
    (ports : Array LPortId) : Option (Array LPortId) :=
  if ports.size < 2 then none
  else if portsSorted a s useSnap bary ports (ports.size > 16) then none
  else
    let (sides, barys) := portKeys a s useSnap bary ports 0 (ByteArray.emptyWithCapacity ports.size)
      (FloatArray.emptyWithCapacity ports.size)
    let perm := keyedStableSort ports.size fun i j =>
      portKeyGreater (sides.get! i) (barys.get! i) (sides.get! j) (barys.get! j)
    some (perm.map fun k => ports[k]!)

/-- Single-side sortedness check over `ports[i:hi)` (all ports belong to the same side): returns
`0` if already sorted with no NaN, `1` if unsorted with no NaN seen so far, or `2` if NaN seen. -/
private partial def sideSliceStatusU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (bary : FloatArray) (nPortsU : USize) (hBary : nPortsU.toNat ≤ bary.size)
    (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize) (prevB : Float) : UInt8 :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pidU := (densePortIdU portBaseU portHi portIdxToPid hPortHi (ports.uget i hj)).toUSize
    let b := if hb : pidU < nPortsU then
        bary.uget pidU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary)
      else floatZero
    if b != b then 2
    else if baryGreaterNoNaN prevB b then 1
    else sideSliceStatusU portBaseU portHi portIdxToPid hPortHi bary nPortsU hBary ports hi hHi (i + 1) b
  else 0

/-- Reads the barycenters of `ports[i:hi)` into `acc`, returning `none` if any port has a NaN
barycenter. -/
private partial def extractSideBarysNoNaNU (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (bary : FloatArray) (nPortsU : USize) (hBary : nPortsU.toNat ≤ bary.size)
    (ports : Array LPortId) (hi : USize) (hHi : hi.toNat ≤ ports.size) (i : USize) (acc : FloatArray) :
    Option FloatArray :=
  if h : i < hi then
    have hj : i.toNat < ports.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let pidU := (densePortIdU portBaseU portHi portIdxToPid hPortHi (ports.uget i hj)).toUSize
    let b := if hb : pidU < nPortsU then
        bary.uget pidU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary)
      else floatZero
    if b != b then none
    else extractSideBarysNoNaNU portBaseU portHi portIdxToPid hPortHi bary nPortsU hBary ports hi hHi (i + 1) (acc.push b)
  else some acc

/-- Unchecked `USize` in-place parallel insertion sort of `(barys[0:cnt), ports[off:off+cnt))` by
`baryGreaterNoNaN` (zero heap allocation). -/
private partial def sortSideSliceInsertU (off cnt : USize) (hNoWrap : off.toNat + cnt.toNat < 2 ^ System.Platform.numBits)
    (i : USize) (inserting : Bool) (j : USize) (bx : Float) (px : LPortId)
    (barys : FloatArray) (ports : Array LPortId)
    (hB : cnt.toNat ≤ barys.size) (hP : off.toNat + cnt.toNat ≤ ports.size) : Array LPortId :=
  if inserting then
    if hjLt : j < cnt then
      have hjB : j.toNat < barys.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hjLt) hB
      have hjP : (off + j).toNat < ports.size := by
        have hlt : j.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hjLt
        have hadd : (off + j).toNat = off.toNat + j.toNat := by
          rw [USize.toNat_add, Nat.mod_eq_of_lt]; omega
        omega
      if h0 : 0 < j then
        let jm1 := j - 1
        have hjm1Nat : jm1.toNat = j.toNat - 1 := by
          have hlt : 0 < j.toNat := USize.lt_iff_toNat_lt.mp h0
          simpa [jm1] using USize.toNat_sub_of_le (a := j) (b := 1) (by rw [USize.le_iff_toNat_le]; simp; omega)
        have hjm1B : jm1.toNat < barys.size := by
          have hlt : j.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hjLt
          omega
        let by' := barys.uget jm1 hjm1B
        if baryGreaterNoNaN by' bx then
          have hjm1P : (off + jm1).toNat < ports.size := by
            have hlt : j.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hjLt
            have hadd : (off + jm1).toNat = off.toNat + jm1.toNat := by
              rw [USize.toNat_add, Nat.mod_eq_of_lt]; omega
            omega
          let py := ports.uget (off + jm1) hjm1P
          let barys' := barys.uset j by' hjB
          let ports' := ports.uset (off + j) py hjP
          have hB' : cnt.toNat ≤ barys'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hB
          have hP' : off.toNat + cnt.toNat ≤ ports'.size := by simpa [ports'] using hP
          sortSideSliceInsertU off cnt hNoWrap i true jm1 bx px barys' ports' hB' hP'
        else
          let barys' := barys.uset j bx hjB
          let ports' := ports.uset (off + j) px hjP
          have hB' : cnt.toNat ≤ barys'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hB
          have hP' : off.toNat + cnt.toNat ≤ ports'.size := by simpa [ports'] using hP
          sortSideSliceInsertU off cnt hNoWrap (i + 1) false 0 floatZero default barys' ports' hB' hP'
      else
        let barys' := barys.uset j bx hjB
        let ports' := ports.uset (off + j) px hjP
        have hB' : cnt.toNat ≤ barys'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hB
        have hP' : off.toNat + cnt.toNat ≤ ports'.size := by simpa [ports'] using hP
        sortSideSliceInsertU off cnt hNoWrap (i + 1) false 0 floatZero default barys' ports' hB' hP'
    else ports
  else if hiLt : i < cnt then
    if h0 : 0 < i then
      let im1 := i - 1
      have him1Nat : im1.toNat = i.toNat - 1 := by
        have hlt : 0 < i.toNat := USize.lt_iff_toNat_lt.mp h0
        simpa [im1] using USize.toNat_sub_of_le (a := i) (b := 1) (by rw [USize.le_iff_toNat_le]; simp; omega)
      have hiB : i.toNat < barys.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hiLt) hB
      have him1B : im1.toNat < barys.size := by
        have hlt : i.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hiLt
        omega
      let bx := barys.uget i hiB
      let by' := barys.uget im1 him1B
      if baryGreaterNoNaN by' bx then
        have hiP : (off + i).toNat < ports.size := by
          have hlt : i.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hiLt
          have hadd : (off + i).toNat = off.toNat + i.toNat := by
            rw [USize.toNat_add, Nat.mod_eq_of_lt]; omega
          omega
        have him1P : (off + im1).toNat < ports.size := by
          have hlt : i.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp hiLt
          have hadd : (off + im1).toNat = off.toNat + im1.toNat := by
            rw [USize.toNat_add, Nat.mod_eq_of_lt]; omega
          omega
        let px := ports.uget (off + i) hiP
        let py := ports.uget (off + im1) him1P
        let barys' := barys.uset i by' hiB
        let ports' := ports.uset (off + i) py hiP
        have hB' : cnt.toNat ≤ barys'.size := by rw [BinaryIndexedTree.floatArray_size_uset]; exact hB
        have hP' : off.toNat + cnt.toNat ≤ ports'.size := by simpa [ports'] using hP
        sortSideSliceInsertU off cnt hNoWrap i true im1 bx px barys' ports' hB' hP'
      else
        sortSideSliceInsertU off cnt hNoWrap (i + 1) false 0 floatZero default barys ports hB hP
    else
      sortSideSliceInsertU off cnt hNoWrap (i + 1) false 0 floatZero default barys ports hB hP
  else ports

/-- Copies `origSlice[perm[k]]` into `ports[off + k]` for `k ∈ [i, cnt)` with unchecked `USize` indexing. -/
private partial def writeSlicePermU (perm : Array Nat) (origSlice : Array LPortId) (off cnt : USize)
    (hNoWrap : off.toNat + cnt.toNat < 2 ^ System.Platform.numBits) (hPerm : cnt.toNat ≤ perm.size) (i : USize)
    (ports : Array LPortId) (hP : off.toNat + cnt.toNat ≤ ports.size) : Array LPortId :=
  if h : i < cnt then
    have hiPerm : i.toNat < perm.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hPerm
    let srcIdx := perm.uget i hiPerm
    if hs : srcIdx < origSlice.size then
      let p := origSlice[srcIdx]
      let dst := off + i
      have hDst : dst.toNat < ports.size := by
        have hiLt : i.toNat < cnt.toNat := USize.lt_iff_toNat_lt.mp h
        have hadd : dst.toNat = off.toNat + i.toNat := by
          rw [USize.toNat_add, Nat.mod_eq_of_lt]; omega
        omega
      let ports' := ports.uset dst p hDst
      have hP' : off.toNat + cnt.toNat ≤ ports'.size := by simpa [ports'] using hP
      writeSlicePermU perm origSlice off cnt hNoWrap hPerm (i + 1) ports' hP'
    else writeSlicePermU perm origSlice off cnt hNoWrap hPerm (i + 1) ports hP
  else ports

/-- `sort_ports(node)` (`sortPortsLock`) with the keys read from the snapshot (`useSnap`, see
`keySide`) or live. -/
def sortPortsWith (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (st : BarycenterPortDistributorState)
    (node : LNodeId) : Array LPortId :=
  let ports := (a.node node).ports
  (sortPortsChanged? a s useSnap st.portBarycenter ports).getD ports

/-- `sort_ports(node)` (lock path): the current ports sorted by (side, barycenter, index). The
stable sort only ever compares an element with one that was before it in the input, so the index
tie-break never decides and the ports are sorted directly by (side, barycenter); an already sorted
list is returned as it is (up to 16 ports `stableSort` is one insertion sort, which leaves a list
without neighbours in the wrong order unchanged even with NaN barycenters; beyond, only without
NaN). Otherwise the keys are read once and `keyedStableSort` sorts their positions (the same
comparisons and moves as `stableSort ports comparePortsBySideAndBarycenter`). -/
def sortPortsLock (a : LGraphArena) (st : BarycenterPortDistributorState) (node : LNodeId) : Array LPortId :=
  sortPortsWith a {} false st node

/-- Whether ports `xs[i:]` and `ys[i:]` are the same. -/
partial def samePortsFrom (xs ys : Array LPortId) (i : Nat) : Bool :=
  if h : i < xs.size then
    if h2 : i < ys.size then xs[i].idx == ys[i].idx && samePortsFrom xs ys (i + 1) else false
  else true

/-- Whether two port lists are the same. -/
@[inline] def samePorts (xs ys : Array LPortId) : Bool := xs.size == ys.size && samePortsFrom xs ys 0

/-- End of the maximal run of ports on `side` starting before `j`. -/
partial def runEnd (a : LGraphArena) (ports : Array LPortId) (side : PortSide) (j : Nat) : Nat :=
  if h : j < ports.size then
    if sideIs (a.port ports[j]).side side then runEnd a ports side (j + 1) else j
  else j

/-- The final test of `runsMatch`: per side ordinal `o ≥ k`, a side with a run must have matched its
last run, a side without one must have no cached entry. -/
partial def sidesMatch (idx : Array (Option (Nat × Nat))) (k : Nat) (seen bad : UInt8) : Bool :=
  if k < 5 then
    let bit : UInt8 := (1 : UInt8) <<< k.toUInt8
    let ok := if seen &&& bit != 0 then bad &&& bit == 0
      else match idx[k]? with
        | some none => true
        | _ => false
    ok && sidesMatch idx (k + 1) seen bad
  else true

/-- Whether `LNode.findPortIndices()` of `ports` equals `idx`: walks the maximal side runs from
`ports[i]` (the entry of a side is its last run), `seen`/`bad` flag the sides with a run and those
whose last run so far does not match. -/
partial def runsMatch (a : LGraphArena) (ports : Array LPortId) (idx : Array (Option (Nat × Nat))) (i : Nat)
    (seen bad : UInt8) : Bool :=
  if h : i < ports.size then
    let side := (a.port ports[i]).side
    let o := ElkEnum.ordinal side
    let l := runEnd a ports side (i + 1)
    let ok := match idx[o]? with
      | some (some (first, last)) => first == i && last == l
      | _ => false
    let bit : UInt8 := (1 : UInt8) <<< o.toUInt8
    runsMatch a ports idx l (seen ||| bit) (if ok then bad &&& ~~~bit else bad ||| bit)
  else sidesMatch idx 0 seen bad

/-- Whether `cachePortSides()` on a node with port list `ports` would leave its cache unchanged:
the cache is enabled and its stored indices equal `findPortIndices()` of `ports`. -/
def portSideCacheMatches (a : LGraphArena) (nd : LNode) (ports : Array LPortId) : Bool :=
  if !nd.portSidesCached then false
  else match nd.portSideIndices with
    | none => false
    | some idx => idx.size == 5 && runsMatch a ports idx 0 0 0

/-! ## The distributor -/

/-- `AbstractBarycenterPortDistributor` (with its rank strategy). -/
structure AbstractBarycenterPortDistributor where
  /-- `strategy`. -/
  strategy : PortRankStrategy
  /-- The mutable fields. -/
  state : IO.Ref BarycenterPortDistributorState
  /-- `snapshot` (`set_snapshot`). -/
  snapshot : IO.Ref (Option CrossMinSnapshot)

namespace AbstractBarycenterPortDistributor

/-- `AbstractBarycenterPortDistributor::new(num_layers, strategy)`. -/
def new (numLayers : Nat) (strategy : PortRankStrategy) : BaseIO AbstractBarycenterPortDistributor := do
  return {
    strategy
    state := ← IO.mkRef { nodePositions := Array.replicate numLayers #[] }
    snapshot := ← IO.mkRef none }

/-- `set_snapshot(snapshot)` (`BarycenterPortDistributor` trait). -/
def setSnapshot (d : AbstractBarycenterPortDistributor) (s : CrossMinSnapshot) : BaseIO Unit := d.snapshot.set (some s)

/-- `port_ranks()` (shared until the next update). -/
def portRanksF (d : AbstractBarycenterPortDistributor) : BaseIO FloatArray := do
  return (← d.state.get).portRanks

/-- `port_ranks()` (a copy). -/
def portRanks (d : AbstractBarycenterPortDistributor) : BaseIO (Array Float) := do
  return (← d.state.get).portRanks.data

/-- `port_barycenter` (a copy; testing/debugging). -/
def portBarycenters (d : AbstractBarycenterPortDistributor) : BaseIO (Array Float) := do
  return (← d.state.get).portBarycenter.data

/-- The node loop of `calculate_port_ranks` in the snapshot path. -/
partial def calculatePortRanksSnapLoop (strategy : PortRankStrategy) (s : CrossMinSnapshot) (a : LGraphArena)
    (layer : Array LNodeId) (portType : PortType) (i : Nat) (rankSum : Float) (st : BarycenterPortDistributorState) :
    BarycenterPortDistributorState :=
  if h : i < layer.size then
    let node := layer[i]
    let ports := (a.node node).ports
    -- `rankCounts`, with the `RankCounts` built in each branch (no join point, so it is not allocated)
    let flat1 := s.nodeMap.get node.idx
    let flat := flat1 - 1
    if flat1 != 0 && !s.nodeHasNestedGraph flat && flat < s.nodeMaxPortIds.size then
      let k : RankCounts :=
        ⟨s.nodeInputCounts[flat]!, s.nodeNorthInputCounts[flat]!, s.nodeOutputCounts[flat]!, s.nodeMaxPortIds[flat]!⟩
      let st := match strategy with
        | .nodeRelative => ranksNodeRelativeSnap s k ports st rankSum portType
        | .layerTotal => ranksLayerTotalSnap s k ports st rankSum portType
      calculatePortRanksSnapLoop strategy s a layer portType (i + 1) (f32t (rankSum + consumedRankOf strategy k portType)) st
    else
      let k := rankCounts s node ports
      let st := match strategy with
        | .nodeRelative => ranksNodeRelativeSnap s k ports st rankSum portType
        | .layerTotal => ranksLayerTotalSnap s k ports st rankSum portType
      calculatePortRanksSnapLoop strategy s a layer portType (i + 1) (f32t (rankSum + consumedRankOf strategy k portType)) st
  else st

/-- Fast node loop of `calculate_port_ranks` in the dense snapshot path: hoists snapshot tables and
`portRanks` out of `BarycenterPortDistributorState` to avoid per-node struct repack and capacity
checks, handing off to `calculatePortRanksSnapLoop` on hierarchical or out-of-capacity nodes. -/
private partial def calculatePortRanksSnapFastU (strategy : PortRankStrategy) (s : CrossMinSnapshot)
    (a : LGraphArena) (aNodes : Array LNode)
    (nodeBaseU : USize) (nodeHi : Nat) (nodeDense : Array Nat)
    (hNodeHi : nodeHi = nodeBaseU.toNat + nodeDense.size ∧ nodeHi < 2 ^ System.Platform.numBits)
    (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (portFlags : ByteArray) (nPortsU : USize) (hFlags : nPortsU.toNat ≤ portFlags.size)
    (nodeNested : Array Bool)
    (nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds : Array Nat)
    (layer : Array LNodeId) (portType : PortType) (hi : USize) (hHi : hi.toNat ≤ layer.size)
    (i : USize) (rankSum : Float) (ranks : FloatArray) (hRanks : nPortsU.toNat ≤ ranks.size)
    (shell : BarycenterPortDistributorState) :
    BarycenterPortDistributorState :=
  if h : i < hi then
    have hiL : i.toNat < layer.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let node := layer.uget i hiL
    let flat1 :=
      if hLt : node.idx < nodeHi then
        let idxU := node.idx.toUSize
        if hGe : nodeBaseU ≤ idxU then
          have hOff : (idxU - nodeBaseU).toNat < nodeDense.size := by
            have hIdxU : idxU.toNat = node.idx := Nat.mod_eq_of_lt (Nat.lt_trans hLt hNodeHi.2)
            have hGeNat : nodeBaseU.toNat ≤ idxU.toNat := USize.le_iff_toNat_le.mp hGe
            have hSub : (idxU - nodeBaseU).toNat = idxU.toNat - nodeBaseU.toNat :=
              USize.toNat_sub_of_le (a := idxU) (b := nodeBaseU) hGe
            omega
          nodeDense.uget (idxU - nodeBaseU) hOff
        else 0
      else 0
    let flat := flat1 - 1
    if hOk : flat1 != 0 ∧ flat < nodeNested.size ∧ flat < nodeMaxPortIds.size then
      if !nodeNested[flat] && nodeMaxPortIds[flat] ≤ ranks.size then
        let ports := (if ha : node.idx < aNodes.size then aNodes[node.idx] else default).ports
        match strategy, portType with
        | .layerTotal, .output =>
          let outs := nodeOutputCounts[flat]!
          if outs == 0 then
            calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
              portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
              nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
              layer portType hi hHi (i + 1) rankSum ranks hRanks shell
          else
            let pHi := ports.size.toUSize
            let ranks' := if hp : pHi.toNat = ports.size then
                assignOutputRanksLayerTotalDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                  ports pHi (by omega) 0 rankSum floatZero ranks hRanks
              else assignOutputRanksLayerTotal s ports 0 rankSum floatZero ranks
            if hR' : nPortsU.toNat ≤ ranks'.size then
              calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
                portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
                layer portType hi hHi (i + 1) (ltStart rankSum outs) ranks' hR' shell
            else calculatePortRanksSnapLoop strategy s a layer portType (i + 1).toNat (ltStart rankSum outs) { shell with portRanks := ranks' }
        | .layerTotal, .input =>
          let ins := nodeInputCounts[flat]!
          if ins == 0 then
            calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
              portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
              nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
              layer portType hi hHi (i + 1) rankSum ranks hRanks shell
          else
            let nIns := nodeNorthInputCounts[flat]!
            let pHi := ports.size.toUSize
            let ranks' := if hp : pHi.toNat = ports.size then
                assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                  ports pHi (by omega) 0 floatOne (ltStart rankSum nIns) (ltStart rankSum ins) ranks hRanks
              else assignInputRanks s ports 0 floatOne (ltStart rankSum nIns) (ltStart rankSum ins) ranks
            if hR' : nPortsU.toNat ≤ ranks'.size then
              calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
                portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
                layer portType hi hHi (i + 1) (ltStart rankSum ins) ranks' hR' shell
            else calculatePortRanksSnapLoop strategy s a layer portType (i + 1).toNat (ltStart rankSum ins) { shell with portRanks := ranks' }
        | .nodeRelative, .input =>
          let ins := nodeInputCounts[flat]!
          if ins == 0 then
            calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
              portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
              nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
              layer portType hi hHi (i + 1) (f32t (rankSum + floatOne)) ranks hRanks shell
          else
            let nIns := nodeNorthInputCounts[flat]!
            let incr := nrIncr ins
            let pHi := ports.size.toUSize
            let ranks' := if hp : pHi.toNat = ports.size then
                assignInputRanksDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                  ports pHi (by omega) 0 incr (nrNorthStart rankSum nIns incr) (nrRestStart rankSum incr) ranks hRanks
              else assignInputRanks s ports 0 incr (nrNorthStart rankSum nIns incr) (nrRestStart rankSum incr) ranks
            if hR' : nPortsU.toNat ≤ ranks'.size then
              calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
                portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
                layer portType hi hHi (i + 1) (f32t (rankSum + floatOne)) ranks' hR' shell
            else calculatePortRanksSnapLoop strategy s a layer portType (i + 1).toNat (f32t (rankSum + floatOne)) { shell with portRanks := ranks' }
        | .nodeRelative, .output =>
          let outs := nodeOutputCounts[flat]!
          if outs == 0 then
            calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
              portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
              nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
              layer portType hi hHi (i + 1) (f32t (rankSum + floatOne)) ranks hRanks shell
          else
            let incr := nrIncr outs
            let pHi := ports.size.toUSize
            let ranks' := if hp : pHi.toNat = ports.size then
                assignOutputRanksNodeRelativeDenseU portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                  ports pHi (by omega) 0 incr (f32t (rankSum + incr)) ranks hRanks
              else assignOutputRanksNodeRelative s ports 0 incr (f32t (rankSum + incr)) ranks
            if hR' : nPortsU.toNat ≤ ranks'.size then
              calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
                portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
                nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
                layer portType hi hHi (i + 1) (f32t (rankSum + floatOne)) ranks' hR' shell
            else calculatePortRanksSnapLoop strategy s a layer portType (i + 1).toNat (f32t (rankSum + floatOne)) { shell with portRanks := ranks' }
        | .nodeRelative, .undefined =>
          calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
            portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
            nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
            layer portType hi hHi (i + 1) (f32t (rankSum + floatOne)) ranks hRanks shell
        | .layerTotal, .undefined =>
          calculatePortRanksSnapFastU strategy s a aNodes nodeBaseU nodeHi nodeDense hNodeHi
            portBaseU portHi portIdxToPid hPortHi portFlags nPortsU hFlags
            nodeNested nodeInputCounts nodeNorthInputCounts nodeOutputCounts nodeMaxPortIds
            layer portType hi hHi (i + 1) rankSum ranks hRanks shell
      else
        calculatePortRanksSnapLoop strategy s a layer portType i.toNat rankSum { shell with portRanks := ranks }
    else
      calculatePortRanksSnapLoop strategy s a layer portType i.toNat rankSum { shell with portRanks := ranks }
  else { shell with portRanks := ranks }

/-- `calculate_port_ranks(layer, port_type)` on an explicit state. -/
def calculatePortRanksPure (strategy : PortRankStrategy) (snap : Option CrossMinSnapshot) (a : LGraphArena)
    (st : BarycenterPortDistributorState) (layer : Array LNodeId) (portType : PortType) : BarycenterPortDistributorState :=
  match snap with
  | some s =>
    let hi := layer.size.toUSize
    let nodeBaseU := s.nodeMap.base.toUSize
    let nodeHi := s.nodeMap.base + s.nodeMap.dense.size
    let portBaseU := s.portMap.base.toUSize
    let portHi := s.portMap.base + s.portIdxToPid.size
    let nPortsU := s.nPorts.toUSize
    if hFast : s.portMap.isDense ∧ s.nodeMap.isDense ∧ s.nPorts ≤ st.portRanks.size ∧ hi.toNat = layer.size ∧
        nodeBaseU.toNat = s.nodeMap.base ∧ nodeHi < 2 ^ System.Platform.numBits ∧
        portBaseU.toNat = s.portMap.base ∧ portHi < 2 ^ System.Platform.numBits ∧
        nPortsU.toNat = s.nPorts ∧ s.nPorts ≤ s.portFlags.size then
      let ranks := st.portRanks
      let shell := { st with portRanks := FloatArray.empty }
      calculatePortRanksSnapFastU strategy s a a.nodes nodeBaseU nodeHi s.nodeMap.dense (by constructor <;> omega)
        portBaseU portHi s.portIdxToPid (by constructor <;> omega) s.portFlags nPortsU (by omega)
        s.nodeNested s.nodeInputCounts s.nodeNorthInputCounts s.nodeOutputCounts s.nodeMaxPortIds
        layer portType hi (by omega) 0 floatZero ranks (by dsimp [ranks]; omega) shell
    else
      calculatePortRanksSnapLoop strategy s a layer portType 0 floatZero st
  | none => Id.run do
    let mut st := st
    let mut consumedRank : Float := 0.0
    for node in layer do
      let (st', consumed) := ranksForNode strategy none a node st consumedRank portType
      st := st'
      consumedRank := f32t (consumedRank + consumed)
    return st

/-- `calculate_port_ranks(layer, port_type)` on an explicit state. -/
def calculatePortRanksOn (d : AbstractBarycenterPortDistributor) (st : BarycenterPortDistributorState)
    (layer : Array LNodeId) (portType : PortType) : LayeredM BarycenterPortDistributorState := do
  return calculatePortRanksPure d.strategy (← d.snapshot.get) (← get) st layer portType

/-- A `PortType` as a non-zero code (`rankedType`). -/
@[inline] def portTypeCode : PortType → UInt8
  | .undefined => 1
  | .input => 2
  | .output => 3

/-- `calculate_port_ranks(layer, port_type)`: ranks of the layer's ports of the given type,
written to the rank array. The layer and type are remembered (`rankedLayer`/`rankedType`). -/
def calculatePortRanks (d : AbstractBarycenterPortDistributor) (layer : Array LNodeId) (portType : PortType) :
    LayeredM Unit := do
  let st ← d.state.swap {}
  let st ← d.calculatePortRanksOn st layer portType
  d.state.set { st with rankedLayer := layer, rankedType := portTypeCode portType }

/-- Writes a sorted port list and refreshes an existing port side cache without enabling caching
on uncached nodes (Java only calls `cachePortSides` in `PortListSorter` and `SweepCopy`). The node
is left untouched when the list and its side cache would not change. -/
private def setPorts (node : LNodeId) (ports : Array LPortId) : LayeredM Unit := do
  let a ← get
  let nd := a.node node
  let samePortList := samePorts nd.ports ports
  if !nd.portSidesCached then
    if !samePortList then
      modifyNode node fun x => { x with ports := ports }
    return
  let cacheMatches := portSideCacheMatches a nd ports
  if samePortList && cacheMatches then return
  modifyNode node fun x => { x with ports := ports }
  if !cacheMatches then
    cachePortSides node

/-- The `sortedOnce` flag of a flat node: `0` never sorted, `1` sorted, `2` sorted and sorting the
result again with the same barycenters returns it unchanged, `3` additionally every port has a
non-NaN barycenter so a single-side update only needs to sort that side's slice (see
`distributePortsSnap`). -/
@[inline] def sortedOnceFlag (st : BarycenterPortDistributorState) (flat : Nat) : UInt8 :=
  if h : flat < st.sortedOnce.size then st.sortedOnce[flat] else 0

/-- Sets the `sortedOnce` flag of a flat node (the flags grow to `n` entries on first use). -/
def markSortedOnce (st : BarycenterPortDistributorState) (flat n : Nat) (flag : UInt8) : BarycenterPortDistributorState :=
  match st with
  | { portRanks, nodePositions, portBarycenter, nPorts, minBarycenter, maxBarycenter, inLayerPortIds, sortedOnce,
      rankedLayer, rankedType } =>
    let sortedOnce := if flat < sortedOnce.size then sortedOnce
      else
        let target := max n (flat + 1)
        sortedOnce ++ ByteArray.mk (Array.replicate (target - sortedOnce.size) 0)
    { portRanks, nodePositions, portBarycenter, nPorts, minBarycenter, maxBarycenter, inLayerPortIds,
      sortedOnce := sortedOnce.set! flat flag, rankedLayer, rankedType }

/-- Whether no port of `ports[i:]` has a NaN barycenter. -/
partial def noNaNBarycenterFrom (a : LGraphArena) (s : CrossMinSnapshot) (useSnap : Bool) (bary : FloatArray)
    (ports : Array LPortId) (i : Nat) : Bool :=
  if h : i < ports.size then
    let b := bary.get! (keyIndex a s useSnap ports[i])
    b == b && noNaNBarycenterFrom a s useSnap bary ports (i + 1)
  else true

/-- `*ports_mut() = ports; cache_port_sides()` for a node without nested graph in the snapshot
path. Such a node's port list is only ever replaced by `sortPortsLock` (a permutation sorted by side)
while the snapshot is used, and port sides do not change; so once a sorted list was written and its
side cache made to match (`setPorts`), every later sorted list has the same side runs and the cache
matches it as well: only the list is compared and written. `flag` is the new `sortedOnce` flag. -/
private def setPortsSnap (st : BarycenterPortDistributorState) (flat nNodes : Nat) (node : LNodeId)
    (ports : Array LPortId) (flag : UInt8) : LayeredM BarycenterPortDistributorState := do
  let old := sortedOnceFlag st flat
  if old != 0 then
    if !samePorts (← getNode node).ports ports then
      modifyNode node fun x => { x with ports := ports }
    return if old == flag then st else markSortedOnce st flat nNodes flag
  else
    setPorts node ports
    return markSortedOnce st flat nNodes flag

/-- Snapshot `sortPortsChanged?` returning also the resulting `sortedOnce` flag (`3` no NaN,
`2` NaN with `≤ 16` ports, `1` NaN with `> 16` ports). -/
private def sortPortsChangedSnapWithFlag? (a : LGraphArena) (s : CrossMinSnapshot) (bary : FloatArray)
    (ports : Array LPortId) : Option (Array LPortId) × UInt8 :=
  if ports.size < 2 then
    if h : ports.size = 1 then
      let pid := if s.portMap.isDense then densePortIdDirect s.portMap.base s.portIdxToPid (ports[0]'(by omega))
        else s.portId (ports[0]'(by omega))
      let b := bary.get! pid
      (none, if b == b then 3 else 2)
    else (none, 3)
  else
    let status := portsSortedSnapStatus a s bary ports (ports.size > 16)
    if status == 2 then (none, 3)
    else if status == 1 then (none, 2)
    else
      let hi := ports.size.toUSize
      if hHi : s.portMap.isDense ∧ hi.toNat = ports.size then
        let (sides, barys, hasNaN) := portKeysSnapDenseU s.portMap.base s.portIdxToPid s.portFlags bary ports
          hi (by omega) 0 (ByteArray.emptyWithCapacity ports.size) (FloatArray.emptyWithCapacity ports.size) false
        let perm := keyedStableSort ports.size fun i j =>
          portKeyGreater (sides.get! i) (barys.get! i) (sides.get! j) (barys.get! j)
        let flag : UInt8 := if !hasNaN then 3 else if ports.size <= 16 then 2 else 1
        (some (perm.map fun k => ports[k]!), flag)
      else
        let (sides, barys) := portKeys a s true bary ports 0 (ByteArray.emptyWithCapacity ports.size)
          (FloatArray.emptyWithCapacity ports.size)
        let perm := keyedStableSort ports.size fun i j =>
          portKeyGreater (sides.get! i) (barys.get! i) (sides.get! j) (barys.get! j)
        let sorted := perm.map fun k => ports[k]!
        let flag : UInt8 := if noNaNBarycenterFrom a s true bary sorted 0 then 3
          else if sorted.size <= 16 then 2 else 1
        (some sorted, flag)

/-- Decision for single-side fast sorting of `ports[off : off + cnt)`. -/
private inductive SideSortAction where
  | alreadySorted
  | swapTwo
  | insertSort (barys : FloatArray)
  | mergeSort (perm : Array Nat) (origSlice : Array LPortId)
  | fallback

/-- Inspects `ports[off : off + cnt)` for single-side fast sorting (assuming all ports in that
slice belong to the same side and all other sides have no NaN and are already sorted). -/
@[inline] private def decideSideSort (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (bary : FloatArray) (nPortsU : USize) (hBary : nPortsU.toNat ≤ bary.size)
    (ports : Array LPortId) (off cnt total : Nat) : SideSortAction :=
  if hBounds : ports.size = total ∧ off + cnt ≤ ports.size then
    if cnt == 2 then
      if h1 : off + 1 < ports.size then
        let pid0U := (densePortIdU portBaseU portHi portIdxToPid hPortHi (ports[off]'(by omega))).toUSize
        let pid1U := (densePortIdU portBaseU portHi portIdxToPid hPortHi ports[off + 1]).toUSize
        let b0 := if hb : pid0U < nPortsU then
            bary.uget pid0U (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary)
          else floatZero
        let b1 := if hb : pid1U < nPortsU then
            bary.uget pid1U (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary)
          else floatZero
        if b0 != b0 || b1 != b1 then .fallback
        else if baryGreaterNoNaN b0 b1 then .swapTwo
        else .alreadySorted
      else .fallback
    else
      let offU := off.toUSize
      let cntU := cnt.toUSize
      let endU := (off + cnt).toUSize
      if hU : offU.toNat = off ∧ cntU.toNat = cnt ∧ endU.toNat = off + cnt ∧ off + cnt < 2 ^ System.Platform.numBits ∧ off < ports.size then
        let pid0U := (densePortIdU portBaseU portHi portIdxToPid hPortHi (ports[off]'(hU.2.2.2.2))).toUSize
        let b0 := if hb : pid0U < nPortsU then
            bary.uget pid0U (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary)
          else floatZero
        if b0 != b0 then .fallback
        else
          let status := sideSliceStatusU portBaseU portHi portIdxToPid hPortHi bary nPortsU hBary ports endU (by omega) (offU + 1) b0
          if status == 0 then .alreadySorted
          else if status == 2 then .fallback
          else
            match extractSideBarysNoNaNU portBaseU portHi portIdxToPid hPortHi bary nPortsU hBary ports endU (by omega) offU
                (FloatArray.emptyWithCapacity cnt) with
            | none => .fallback
            | some barys =>
              if cnt <= 16 then .insertSort barys
              else
                let perm := keyedStableSort cnt fun i j => baryGreaterNoNaN (barys.get! i) (barys.get! j)
                .mergeSort perm (ports.extract off (off + cnt))
      else .fallback
  else .fallback

/-- Full snapshot sort and `sortedOnce` update for a stable node. -/
private def finishStableSortSnap (s : CrossMinSnapshot) (st : BarycenterPortDistributorState)
    (flat : Nat) (node : LNodeId) : LayeredM BarycenterPortDistributorState := do
  let a ← get
  let ports := (a.node node).ports
  match sortPortsChangedSnapWithFlag? a s st.portBarycenter ports with
  | (some sorted, flag) =>
    setPortsSnap st flat s.nNodes node sorted flag
  | (none, flag) =>
    let old := sortedOnceFlag st flat
    if old == 0 then
      setPorts node ports
      return markSortedOnce st flat s.nNodes flag
    else return if old == flag then st else markSortedOnce st flat s.nNodes flag

/-- `distribute_ports_snap(node, side, layer_index, layer_size)`. For a node without nested graph the
`PORT_CONSTRAINTS` test reads the captured value (`nodeOrderFixed`, unchanged while the snapshot is
used).

Such a node's port barycenters are only written by this function (for its own ports on the
distributed sides, `distributePortsForSideSnap`), which then sorts its ports, and nothing else
changes its port list. So when the node has no port on `side`, `SOUTH` or `NORTH` (nothing is
written) and its last sort is known to be idempotent (`sortedOnce` flag `≥ 2`), the sort would
return the current list and the call changes nothing. When `sortedOnce == 3` (no NaN on any port)
and the node has no north/south ports and unique port ids, only the contiguous slice of `side`
was modified and can be checked/sorted in place without scanning the other sides. -/
private def distributePortsSnap (s : CrossMinSnapshot) (st : BarycenterPortDistributorState) (node : LNodeId)
    (side : PortSide) (layerIndex layerSize : Nat) : LayeredM BarycenterPortDistributorState := do
  let flat1 := s.nodeMap.get node.idx
  let flat := flat1 - 1
  let stable := flat1 != 0 && !s.nodeHasNestedGraph flat
  if stable then
    if s.nodeOrderFixedAt flat then return st
    let mask := s.nodeSideMask flat
    let hasNS := mask &&& (sideBit .south ||| sideBit .north) != 0
    let hasSide := mask &&& sideBit side != 0
    let oldFlag := sortedOnceFlag st flat
    if !hasSide && !hasNS && oldFlag >= 2 then
      return st
    if !hasNS then
      let sc := sideCode side
      let slot := flat * 5 + sc.toNat
      let st ←
        if !hasSide then pure st
        else if hSlot : sc != 1 ∧ sc != 3 ∧ slot + 1 < s.nodeSidePortStart.size then
          let lo := s.nodeSidePortStart[slot]'(by omega)
          let hi := s.nodeSidePortStart[slot + 1]'(hSlot.2.2)
          let nPortsU := s.nPorts.toUSize
          if hFast : s.nodeEndFlag flat &&& 11 == 8 ∧ nPortsU.toNat = s.nPorts ∧
              s.nPorts ≤ s.portSingleEnd.size ∧ s.nPorts ≤ st.portRanks.size ∧ s.nPorts ≤ st.portBarycenter.size ∧
              hi.toUSize.toNat = hi ∧ hi ≤ s.nodeSidePortIds.size then
            let ranks := st.portRanks
            let bary := st.portBarycenter
            let shell := { st with portBarycenter := FloatArray.empty }
            let bary' := iterateEWSnapNoInLayerU s.nodeSidePortIds s.portSingleEnd s.endIds s.endStart s.endMid
              ranks hi.toUSize (by omega) nPortsU (by omega) (by dsimp [ranks]; omega) lo.toUSize bary (by dsimp [bary]; omega)
            pure { shell with portBarycenter := bary' }
          else if s.nPorts ≤ st.portRanks.size && s.nPorts ≤ st.portBarycenter.size then
            let ranks := st.portRanks
            let bary := st.portBarycenter
            let shell := { st with portRanks := FloatArray.empty, portBarycenter := FloatArray.empty }
            let st := iterateEWSnapLoop s s.portFlags s.portSingleEnd s.endIds s.endStart s.endMid s.portOwners
              s.nodeSidePortIds flat (s.nodeLayerOf flat) s.nPorts lo hi ranks bary floatZero floatZero #[] shell
            if st.inLayerPortIds.isEmpty then pure st
            else
              let inLayer := st.inLayerPortIds
              let minB := st.minBarycenter
              let maxB := st.maxBarycenter
              pure (inLayerPortsSnap s { st with inLayerPortIds := #[] } node (toI32 (s.nodeGraphIdOf flat))
                layerIndex layerSize inLayer minB maxB)
          else
            let a ← get
            pure (distributePortsForSideSnap s a st node flat (s.nodePorts flat) side (toI32 (s.nodeGraphIdOf flat))
              layerIndex layerSize)
        else
          let a ← get
          pure (distributePortsForSideSnap s a st node flat (s.nodePorts flat) side (toI32 (s.nodeGraphIdOf flat))
            layerIndex layerSize)
      let portBaseU := s.portMap.base.toUSize
      let portHi := s.portMap.base + s.portIdxToPid.size
      let nPortsU := s.nPorts.toUSize
      if hSlice : oldFlag == 3 ∧ s.allPortIdsUnique ∧ s.portMap.isDense ∧ s.nPorts ≤ st.portBarycenter.size ∧
          flat * 5 + 5 < s.nodeSidePortStart.size ∧ slot + 1 < s.nodeSidePortStart.size ∧
          portBaseU.toNat = s.portMap.base ∧ portHi < 2 ^ System.Platform.numBits ∧ nPortsU.toNat = s.nPorts then
        let nodeBase := s.nodeSidePortStart[flat * 5]'(by omega)
        let lo := s.nodeSidePortStart[slot]'(by omega)
        let hi := s.nodeSidePortStart[slot + 1]'(hSlice.2.2.2.2.2.1)
        let cnt := hi - lo
        if cnt == 0 then return st
        else if cnt == 1 then
          let pid := s.nodeSidePortIds[lo]!
          let b := if hb : pid < st.portBarycenter.size then
              st.portBarycenter.uget pid.toUSize (Nat.lt_of_le_of_lt (Nat.mod_le pid (2 ^ System.Platform.numBits)) hb)
            else floatZero
          if b == b then return st
          else finishStableSortSnap s st flat node
        else
          let off := lo - nodeBase
          let total := s.nodeSidePortStart[flat * 5 + 5]'(hSlice.2.2.2.2.1) - nodeBase
          let action := decideSideSort portBaseU portHi s.portIdxToPid (by constructor <;> omega)
            st.portBarycenter nPortsU (by omega) (← getNode node).ports off cnt total
          match action with
          | .alreadySorted => return st
          | .swapTwo =>
            modifyNode node fun x => { x with ports := x.ports.swapIfInBounds off (off + 1) }
            return st
          | .insertSort barys =>
            let offU := off.toUSize
            let cntU := cnt.toUSize
            if hU : offU.toNat = off ∧ cntU.toNat = cnt ∧ off + cnt < 2 ^ System.Platform.numBits ∧ cnt ≤ barys.size then
              modifyNode node fun x =>
                if hP : offU.toNat + cntU.toNat ≤ x.ports.size then
                  { x with ports := sortSideSliceInsertU offU cntU (by omega) 1 false 0 floatZero default barys x.ports (by omega) hP }
                else x
              return st
            else finishStableSortSnap s st flat node
          | .mergeSort perm origSlice =>
            let offU := off.toUSize
            let cntU := cnt.toUSize
            if hU : offU.toNat = off ∧ cntU.toNat = cnt ∧ off + cnt < 2 ^ System.Platform.numBits ∧ cnt ≤ perm.size then
              modifyNode node fun x =>
                if hP : offU.toNat + cntU.toNat ≤ x.ports.size then
                  { x with ports := writeSlicePermU perm origSlice offU cntU (by omega) (by omega) 0 x.ports hP }
                else x
              return st
            else finishStableSortSnap s st flat node
          | .fallback => finishStableSortSnap s st flat node
      else
        finishStableSortSnap s st flat node
    else
      let a ← get
      let nodeId := toI32 (s.nodeGraphIdOf flat)
      let portIds := s.nodePorts flat
      let st := if hasSide then distributePortsForSideSnap s a st node flat portIds side nodeId layerIndex layerSize else st
      let st := if mask &&& sideBit .south != 0 then distributePortsForSideSnap s a st node flat portIds .south nodeId layerIndex layerSize else st
      let st := if mask &&& sideBit .north != 0 then distributePortsForSideSnap s a st node flat portIds .north nodeId layerIndex layerSize else st
      finishStableSortSnap s st flat node
  else
    let a ← get
    let fixed := ((a.node node).props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined).isOrderFixed
    if fixed then return st
    let nodeId := toI32 (s.nodeGraphIdOf flat)
    let portIds := s.nodePorts flat
    let st := distributePortsForSideSnap s a st node flat portIds side nodeId layerIndex layerSize
    let st := distributePortsForSideSnap s a st node flat portIds .south nodeId layerIndex layerSize
    let st := distributePortsForSideSnap s a st node flat portIds .north nodeId layerIndex layerSize
    setPorts node (sortPortsWith a s false st node)
    return st

/-- `distribute_ports(node, side, layer_index, layer_size)` (lock path). -/
private def distributePortsLock (st : BarycenterPortDistributorState) (node : LNodeId) (side : PortSide)
    (layerIndex layerSize : Nat) : LayeredM BarycenterPortDistributorState := do
  let a ← get
  let nd := a.node node
  let constraints := nd.props.getD LayeredOptions.PORT_CONSTRAINTS PortConstraints.undefined
  let sidePorts := nd.ports.filter fun p => (a.port p).side == side
  let southPorts := nd.ports.filter fun p => (a.port p).side == .south
  let northPorts := nd.ports.filter fun p => (a.port p).side == .north
  if constraints.isOrderFixed then return st
  let st := distributePortsForIterLock a st node sidePorts nd.id layerIndex layerSize
  let st := distributePortsForIterLock a st node southPorts nd.id layerIndex layerSize
  let st := distributePortsForIterLock a st node northPorts nd.id layerIndex layerSize
  setPorts node (sortPortsLock a st node)
  return st

/-- `distribute_ports(node, side, layer_index, layer_size)`: unless the port order is fixed, the
barycenters of the ports on `side`, `SOUTH` and `NORTH` are computed and the ports sorted. -/
def distributePorts (snap : Option CrossMinSnapshot) (st : BarycenterPortDistributorState) (node : LNodeId)
    (side : PortSide) (layerIndex layerSize : Nat) : LayeredM BarycenterPortDistributorState :=
  match snap with
  | some s => distributePortsSnap s st node side layerIndex layerSize
  | none => distributePortsLock st node side layerIndex layerSize

/-- Dense-snapshot `updateNodePositionsLoop` with `USize` offset lookup and unchecked array writes. -/
private partial def updateNodePositionsDenseU (nodeBaseU : USize) (nodeHi : Nat) (nodeDense nodeGraphIds : Array Nat)
    (hNodeHi : nodeHi = nodeBaseU.toNat + nodeDense.size ∧ nodeHi < 2 ^ System.Platform.numBits)
    (layer : Array LNodeId) (hi : USize) (hHi : hi.toNat ≤ layer.size) (index : USize)
    (positions : Array Nat) : Array Nat :=
  if h : index < hi then
    have hiL : index.toNat < layer.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHi
    let idx := (layer.uget index hiL).idx
    let flat1 :=
      if hLt : idx < nodeHi then
        let idxU := idx.toUSize
        if hGe : nodeBaseU ≤ idxU then
          have hOff : (idxU - nodeBaseU).toNat < nodeDense.size := by
            have hIdxU : idxU.toNat = idx := Nat.mod_eq_of_lt (Nat.lt_trans hLt hNodeHi.2)
            have hGeNat : nodeBaseU.toNat ≤ idxU.toNat := USize.le_iff_toNat_le.mp hGe
            have hSub : (idxU - nodeBaseU).toNat = idxU.toNat - nodeBaseU.toNat :=
              USize.toNat_sub_of_le (a := idxU) (b := nodeBaseU) hGe
            omega
          nodeDense.uget (idxU - nodeBaseU) hOff
        else 0
      else 0
    let flat := flat1 - 1
    let nid := if hf : flat < nodeGraphIds.size then nodeGraphIds[flat] else 0
    let positions' :=
      if hn : nid < positions.size then
        positions.uset nid.toUSize index.toNat (Nat.lt_of_le_of_lt (Nat.mod_le nid (2 ^ System.Platform.numBits)) hn)
      else if nid >>> 32 == 0 then
        (positions ++ Array.replicate (nid + 1 - positions.size) 0).setIfInBounds nid index.toNat
      else positions
    updateNodePositionsDenseU nodeBaseU nodeHi nodeDense nodeGraphIds hNodeHi layer hi hHi (index + 1) positions'
  else positions

/-- The loop of `update_node_positions`: `positions[node id] := index` for `layer[index:]`. -/
partial def updateNodePositionsLoop (snap : Option CrossMinSnapshot) (a : LGraphArena) (layer : Array LNodeId)
    (index : Nat) (positions : Array Nat) : Array Nat :=
  match snap with
  | some s =>
    let hi := layer.size.toUSize
    let idxU := index.toUSize
    let nodeBaseU := s.nodeMap.base.toUSize
    let nodeHi := s.nodeMap.base + s.nodeMap.dense.size
    if hFast : s.nodeMap.isDense ∧ hi.toNat = layer.size ∧ idxU.toNat = index ∧
        nodeBaseU.toNat = s.nodeMap.base ∧ nodeHi < 2 ^ System.Platform.numBits then
      updateNodePositionsDenseU nodeBaseU nodeHi s.nodeMap.dense s.nodeGraphIds (by constructor <;> omega)
        layer hi (by omega) idxU positions
    else if h : index < layer.size then
      let node := layer[index]
      let nid := s.nodeId node
      let positions := if nid >= positions.size && nid >>> 32 == 0 then
          positions ++ Array.replicate (nid + 1 - positions.size) 0
        else positions
      updateNodePositionsLoop snap a layer (index + 1) (positions.setIfInBounds nid index)
    else positions
  | none =>
    if h : index < layer.size then
      let node := layer[index]
      let nid := asUsize (a.node node).id
      let positions := if nid >= positions.size && nid >>> 32 == 0 then
          positions ++ Array.replicate (nid + 1 - positions.size) 0
        else positions
      updateNodePositionsLoop snap a layer (index + 1) (positions.setIfInBounds nid index)
    else positions

/-- `update_node_positions(node_order, current_index)`. -/
def updateNodePositions (snap : Option CrossMinSnapshot) (a : LGraphArena) (st : BarycenterPortDistributorState)
    (order : Array (Array LNodeId)) (currentIndex : Nat) : BarycenterPortDistributorState :=
  if currentIndex < st.nodePositions.size then
    let layer := order[currentIndex]?.getD #[]
    { st with nodePositions := st.nodePositions.modify currentIndex (updateNodePositionsLoop snap a layer 0 ·) }
  else st

/-- `has_nested_graph(node)`. -/
def hasNestedGraph (snap : Option CrossMinSnapshot) (a : LGraphArena) (node : LNodeId) : Bool :=
  match snap with
  | some s => s.nodeHasNestedGraph (s.nodeFlatIndex node)
  | none => (a.node node).nestedGraph.isSome

/-- `is_not_first_layer(length, current_index, is_forward)`. -/
@[inline] def isNotFirstLayer (length currentIndex : Nat) (isForward : Bool) : Bool :=
  if isForward then currentIndex != 0 else currentIndex + 1 < length

/-- `port_type_for(is_forward)`. -/
@[inline] def portTypeFor (isForward : Bool) : PortType := if isForward then .output else .input

/-- Whether two node lists are the same. -/
partial def sameNodesFrom (xs ys : Array LNodeId) (i : Nat) : Bool :=
  if h : i < xs.size then
    if h2 : i < ys.size then xs[i].idx == ys[i].idx && sameNodesFrom xs ys (i + 1) else false
  else true

/-- Result of a fast pure run of `distributeLayerSnapRunU`: next unprocessed index, updated arena
nodes, and updated port barycenters. -/
private structure LayerDistRes where
  nextIndex : Nat
  aNodes : Array LNode
  bary : FloatArray
  deriving Inhabited

/-- Pure layer-level fast port distribution loop for `distributePortsWhileSweeping` (snapshot path):
processes consecutive stable EW-only nodes that already have `sortedOnce == 3` and no in-layer edges
without per-node `LayeredM`/`IO.Ref` traffic, `BarycenterPortDistributorState` shells, or redundant
`hasNestedGraph` lookups. Stops at the first node requiring the general `distributePortsSnap` path. -/
private partial def distributeLayerSnapRunU (nodeBaseU : USize) (nodeHi : Nat) (nodeDense : Array Nat)
    (hNodeHi : nodeHi = nodeBaseU.toNat + nodeDense.size ∧ nodeHi < 2 ^ System.Platform.numBits)
    (portBaseU : USize) (portHi : Nat) (portIdxToPid : Array Nat)
    (hPortHi : portHi = portBaseU.toNat + portIdxToPid.size ∧ portHi < 2 ^ System.Platform.numBits)
    (nodeNested : Array Bool) (nodeOrderFixed : ByteArray) (nodeSideMasks : Array UInt8)
    (nodeEndFlags : ByteArray) (nodeSidePortStart nodeSidePortIds portSingleEnd endIds endStart endMid : Array Nat)
    (sortedOnce : ByteArray) (ranks : FloatArray) (layer : Array LNodeId)
    (hiL : USize) (hHiL : hiL.toNat ≤ layer.size)
    (nPortsU : USize) (hSingle : nPortsU.toNat ≤ portSingleEnd.size) (hRanks : nPortsU.toNat ≤ ranks.size)
    (scNat : Nat) (hSc : scNat < 5) (sideBitVal : UInt8) (skipNested : Bool)
    (i : USize) (aNodes : Array LNode) (bary : FloatArray) (hBary : nPortsU.toNat ≤ bary.size) : LayerDistRes :=
  if h : i < hiL then
    have hiLayer : i.toNat < layer.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp h) hHiL
    let node := layer.uget i hiLayer
    let flat1 :=
      if hLt : node.idx < nodeHi then
        let idxU := node.idx.toUSize
        if hGe : nodeBaseU ≤ idxU then
          have hOff : (idxU - nodeBaseU).toNat < nodeDense.size := by
            have hIdxU : idxU.toNat = node.idx := Nat.mod_eq_of_lt (Nat.lt_trans hLt hNodeHi.2)
            have hGeNat : nodeBaseU.toNat ≤ idxU.toNat := USize.le_iff_toNat_le.mp hGe
            have hSub : (idxU - nodeBaseU).toNat = idxU.toNat - nodeBaseU.toNat :=
              USize.toNat_sub_of_le (a := idxU) (b := nodeBaseU) hGe
            omega
          nodeDense.uget (idxU - nodeBaseU) hOff
        else 0
      else 0
    if flat1 == 0 then ⟨i.toNat, aNodes, bary⟩
    else
      let flat := flat1 - 1
      let nested := if hn : flat < nodeNested.size then nodeNested[flat] else true
      if nested then
        if skipNested then
          distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
            nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
            endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
            skipNested (i + 1) aNodes bary hBary
        else ⟨i.toNat, aNodes, bary⟩
      else if (if hf : flat < nodeOrderFixed.size then nodeOrderFixed[flat] else 0) != 0 then
        distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
          nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
          endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
          skipNested (i + 1) aNodes bary hBary
      else
        let mask := if hm : flat < nodeSideMasks.size then nodeSideMasks[flat] else 0
        let hasNS := mask &&& (sideBit .south ||| sideBit .north) != 0
        let oldFlag := if hs : flat < sortedOnce.size then sortedOnce[flat] else 0
        let ef := if he : flat < nodeEndFlags.size then nodeEndFlags[flat] else 0
        if hFast : !hasNS ∧ oldFlag == 3 ∧ ef &&& 11 == 8 ∧ flat * 5 + 5 < nodeSidePortStart.size then
          if mask &&& sideBitVal == 0 then
            distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
              nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
              endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
              skipNested (i + 1) aNodes bary hBary
          else
            let slot := flat * 5 + scNat
            let nodeBaseP := nodeSidePortStart[flat * 5]'(by omega)
            let lo := nodeSidePortStart[slot]'(by omega)
            let hiS := nodeSidePortStart[slot + 1]'(by omega)
            let hiSU := hiS.toUSize
            if hSlice : hiSU.toNat = hiS ∧ hiS ≤ nodeSidePortIds.size then
              let bary' := iterateEWSnapNoInLayerU nodeSidePortIds portSingleEnd endIds endStart endMid
                ranks hiSU (by omega) nPortsU hSingle hRanks lo.toUSize bary hBary
              if hBary' : nPortsU.toNat ≤ bary'.size then
                let cnt := hiS - lo
                if cnt == 0 then
                  distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                    nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                    endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                    skipNested (i + 1) aNodes bary' hBary'
                else if cnt == 1 then
                  let pidU := nodeSidePortIds[lo]!.toUSize
                  let b := if hb : pidU < nPortsU then
                      bary'.uget pidU (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hb) hBary')
                    else floatZero
                  if b == b then
                    distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                      nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                      endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                      skipNested (i + 1) aNodes bary' hBary'
                  else ⟨i.toNat, aNodes, bary'⟩
                else if hNode : node.idx < aNodes.size then
                  let off := lo - nodeBaseP
                  let total := nodeSidePortStart[flat * 5 + 5]'(hFast.2.2.2) - nodeBaseP
                  let action := decideSideSort portBaseU portHi portIdxToPid hPortHi bary' nPortsU hBary'
                    aNodes[node.idx].ports off cnt total
                  match action with
                  | .alreadySorted =>
                    distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                      nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                      endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                      skipNested (i + 1) aNodes bary' hBary'
                  | .swapTwo =>
                    let nd := aNodes[node.idx]
                    let aNodes0 := aNodes.set node.idx default
                    have hNode0 : node.idx < aNodes0.size := by simpa [aNodes0] using hNode
                    let aNodes' := aNodes0.set node.idx { nd with ports := nd.ports.swapIfInBounds off (off + 1) } hNode0
                    distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                      nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                      endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                      skipNested (i + 1) aNodes' bary' hBary'
                  | .insertSort barys =>
                    let offU := off.toUSize
                    let cntU := cnt.toUSize
                    if hU : offU.toNat = off ∧ cntU.toNat = cnt ∧ off + cnt < 2 ^ System.Platform.numBits ∧ cnt ≤ barys.size then
                      let nd := aNodes[node.idx]
                      let aNodes0 := aNodes.set node.idx default
                      have hNode0 : node.idx < aNodes0.size := by simpa [aNodes0] using hNode
                      let ports' := if hP : offU.toNat + cntU.toNat ≤ nd.ports.size then
                          sortSideSliceInsertU offU cntU (by omega) 1 false 0 floatZero default barys nd.ports (by omega) hP
                        else nd.ports
                      let aNodes' := aNodes0.set node.idx { nd with ports := ports' } hNode0
                      distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                        nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                        endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                        skipNested (i + 1) aNodes' bary' hBary'
                    else ⟨i.toNat, aNodes, bary'⟩
                  | .mergeSort perm origSlice =>
                    let offU := off.toUSize
                    let cntU := cnt.toUSize
                    if hU : offU.toNat = off ∧ cntU.toNat = cnt ∧ off + cnt < 2 ^ System.Platform.numBits ∧ cnt ≤ perm.size then
                      let nd := aNodes[node.idx]
                      let aNodes0 := aNodes.set node.idx default
                      have hNode0 : node.idx < aNodes0.size := by simpa [aNodes0] using hNode
                      let ports' := if hP : offU.toNat + cntU.toNat ≤ nd.ports.size then
                          writeSlicePermU perm origSlice offU cntU (by omega) (by omega) 0 nd.ports hP
                        else nd.ports
                      let aNodes' := aNodes0.set node.idx { nd with ports := ports' } hNode0
                      distributeLayerSnapRunU nodeBaseU nodeHi nodeDense hNodeHi portBaseU portHi portIdxToPid hPortHi
                        nodeNested nodeOrderFixed nodeSideMasks nodeEndFlags nodeSidePortStart nodeSidePortIds portSingleEnd
                        endIds endStart endMid sortedOnce ranks layer hiL hHiL nPortsU hSingle hRanks scNat hSc sideBitVal
                        skipNested (i + 1) aNodes' bary' hBary'
                    else ⟨i.toNat, aNodes, bary'⟩
                  | .fallback => ⟨i.toNat, aNodes, bary'⟩
                else ⟨i.toNat, aNodes, bary'⟩
              else ⟨i.toNat, aNodes, bary'⟩
            else ⟨i.toNat, aNodes, bary⟩
        else ⟨i.toNat, aNodes, bary⟩
  else ⟨hiL.toNat, aNodes, bary⟩

/-- Distributes ports for `layer[start:]` on `side` using `distributeLayerSnapRunU` in batched pure
runs, falling back to `distributePortsSnap` only on nodes that need it. -/
private partial def distributeLayerSnap (s : CrossMinSnapshot) (st : BarycenterPortDistributorState)
    (layer : Array LNodeId) (side : PortSide) (layerIndex : Nat) (skipNested : Bool) (start : Nat) :
    LayeredM BarycenterPortDistributorState := do
  if start >= layer.size then return st
  let sc := sideCode side
  let scNat := sc.toNat
  let hiL := layer.size.toUSize
  let nPortsU := s.nPorts.toUSize
  let startU := start.toUSize
  let nodeBaseU := s.nodeMap.base.toUSize
  let nodeHi := s.nodeMap.base + s.nodeMap.dense.size
  let portBaseU := s.portMap.base.toUSize
  let portHi := s.portMap.base + s.portIdxToPid.size
  if hPre : s.nodeMap.isDense ∧ s.portMap.isDense ∧ s.allPortIdsUnique ∧ sc != 1 ∧ sc != 3 ∧ scNat < 5 ∧
      hiL.toNat = layer.size ∧ startU.toNat = start ∧ nPortsU.toNat = s.nPorts ∧
      s.nPorts ≤ s.portSingleEnd.size ∧ s.nPorts ≤ st.portRanks.size ∧ s.nPorts ≤ st.portBarycenter.size ∧
      nodeBaseU.toNat = s.nodeMap.base ∧ nodeHi < 2 ^ System.Platform.numBits ∧
      portBaseU.toNat = s.portMap.base ∧ portHi < 2 ^ System.Platform.numBits then
    let ranks := st.portRanks
    let bary := st.portBarycenter
    let sortedOnce := st.sortedOnce
    let shell := { st with portBarycenter := FloatArray.empty }
    let (nextIdx, bary') ← modifyGet fun a =>
      let aNodes := a.nodes
      let aShell := { a with nodes := #[] }
      let res := distributeLayerSnapRunU nodeBaseU nodeHi s.nodeMap.dense (by constructor <;> omega)
        portBaseU portHi s.portIdxToPid (by constructor <;> omega)
        s.nodeNested s.nodeOrderFixed s.nodeSideMasks s.nodeEndFlags s.nodeSidePortStart s.nodeSidePortIds
        s.portSingleEnd s.endIds s.endStart s.endMid sortedOnce ranks layer hiL (by omega)
        nPortsU (by omega) (by dsimp [ranks]; omega) scNat hPre.2.2.2.2.2.1 (sideBit side) skipNested startU aNodes bary (by dsimp [bary]; omega)
      ((res.nextIndex, res.bary), { aShell with nodes := res.aNodes })
    let st := { shell with portBarycenter := bary' }
    if hNext : nextIdx < layer.size then
      let node := layer[nextIdx]
      let st ← if skipNested && hasNestedGraph (some s) (← get) node then pure st
        else distributePortsSnap s st node side layerIndex layer.size
      distributeLayerSnap s st layer side layerIndex skipNested (nextIdx + 1)
    else return st
  else
    let mut st := st
    for i in [start : layer.size] do
      let node := layer[i]!
      if !skipNested || !hasNestedGraph (some s) (← get) node then
        st ← distributePortsSnap s st node side layerIndex layer.size
    return st

/-- `distribute_ports_while_sweeping(node_order, current_index, is_forward_sweep)`: ranks of the
fixed layer, distribution on the free layer's sweep side, ranks of the free layer and
distribution on the fixed layer's opposite side (nodes without nested graph); in the first
layer only the free layer is distributed. Always `false` (the distributor does not count).

The ranks of the fixed layer are usually what the barycenter heuristic had the distributor compute
(`calculatePortRanks` of the same layer and port type) just before, while only the free layer was
reordered: when the remembered layer and type match, the ranks are already the ones this
computation would write (they only depend on the fixed layer's node and port order, which nothing
changed since) and it is skipped. Every call forgets the remembered layer. -/
def distributePortsWhileSweeping (d : AbstractBarycenterPortDistributor) (order : Array (Array LNodeId))
    (currentIndex : Nat) (isForwardSweep : Bool) : LayeredM Bool := do
  let snap ← d.snapshot.get
  let mut st ← d.state.swap {}
  let rankedLayer := st.rankedLayer
  let rankedType := st.rankedType
  st := { st with rankedLayer := #[], rankedType := 0 }
  st := updateNodePositions snap (← get) st order currentIndex
  let freeLayer := order[currentIndex]?.getD #[]
  let side : PortSide := if isForwardSweep then .west else .east
  if isNotFirstLayer order.size currentIndex isForwardSweep then
    let fixedLayerIndex := if isForwardSweep then currentIndex - 1 else currentIndex + 1
    let fixedLayer := order[fixedLayerIndex]?.getD #[]
    let ranked := rankedType == portTypeCode (portTypeFor isForwardSweep) && rankedLayer.size == fixedLayer.size &&
      sameNodesFrom rankedLayer fixedLayer 0
    if !ranked then
      st ← d.calculatePortRanksOn st fixedLayer (portTypeFor isForwardSweep)
    match snap with
    | some s =>
      st ← distributeLayerSnap s st freeLayer side currentIndex false 0
      st ← d.calculatePortRanksOn st freeLayer (portTypeFor !isForwardSweep)
      st ← distributeLayerSnap s st fixedLayer side.opposed fixedLayerIndex true 0
    | none =>
      for node in freeLayer do
        st ← distributePortsLock st node side currentIndex freeLayer.size
      st ← d.calculatePortRanksOn st freeLayer (portTypeFor !isForwardSweep)
      for node in fixedLayer do
        if !hasNestedGraph none (← get) node then
          st ← distributePortsLock st node side.opposed fixedLayerIndex fixedLayer.size
  else
    match snap with
    | some s =>
      st ← distributeLayerSnap s st freeLayer side currentIndex false 0
    | none =>
      for node in freeLayer do
        st ← distributePortsLock st node side currentIndex freeLayer.size
  d.state.set st
  return false

/-- `init_at_layer_level(layer_index, node_order)`. -/
def initAtLayerLevel (d : AbstractBarycenterPortDistributor) (l : Nat) (order : Array (Array LNodeId)) : LayeredM Unit := do
  let len := (order[l]?.map (·.size)).getD 0
  d.state.modify fun st =>
    let positions := if l >= st.nodePositions.size then st.nodePositions ++ Array.replicate (l + 1 - st.nodePositions.size) #[]
      else st.nodePositions
    { st with nodePositions := positions.setIfInBounds l (Array.replicate len 0) }

/-- `init_at_node_level(layer_index, node_index, node_order)`: `node.id := nodeIndex` and the
initial position. -/
def initAtNodeLevel (d : AbstractBarycenterPortDistributor) (l n : Nat) (order : Array (Array LNodeId)) : LayeredM Unit := do
  let some node := (order[l]?).bind (·[n]?) | return
  modifyNode node fun x => { x with id := n }
  d.state.modify fun st => { st with
    nodePositions := st.nodePositions.modify l fun positions =>
      let positions := if n >= positions.size then positions ++ Array.replicate (n + 1 - positions.size) 0 else positions
      positions.setIfInBounds n n }

/-- `init_at_port_level(layer_index, node_index, port_index, node_order)`: `port.id := nPorts++`. -/
def initAtPortLevel (d : AbstractBarycenterPortDistributor) (l n p : Nat) (order : Array (Array LNodeId)) : LayeredM Unit := do
  let some node := (order[l]?).bind (·[n]?) | return
  let some port := (← getNode node).ports[p]? | return
  let id := (← d.state.get).nPorts
  modifyPort port fun x => { x with id := id }
  d.state.modify fun st => { st with nPorts := st.nPorts + 1 }

/-- `init_after_traversal()`: zeroed rank and barycenter arrays of `nPorts` entries. -/
def initAfterTraversal (d : AbstractBarycenterPortDistributor) : LayeredM Unit :=
  d.state.modify fun st => { st with
    portRanks := zeros st.nPorts, portBarycenter := zeros st.nPorts }

/-- The `IInitializable` implementation. -/
def initializable (d : AbstractBarycenterPortDistributor) : Initializable where
  initAtLayerLevel := d.initAtLayerLevel
  initAtNodeLevel := d.initAtNodeLevel
  initAtPortLevel := d.initAtPortLevel
  initAfterTraversal := d.initAfterTraversal
  usesEdgeLevel := false

/-- The `ISweepPortDistributor` implementation. -/
def toSweepPortDistributor (d : AbstractBarycenterPortDistributor) : SweepPortDistributor where
  initializable := d.initializable
  distributePortsWhileSweeping := d.distributePortsWhileSweeping

end AbstractBarycenterPortDistributor

end Elk.Alg.Layered.P3Order
