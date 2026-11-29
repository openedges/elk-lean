import Elk.Alg.Layered.P5Edges.Orthogonal.HyperEdgeSegment
import Elk.Graph.ArrayModify
/-!
# `org.eclipse.elk.alg.layered.p5edges.orthogonal.HyperEdgeSegmentDependency`

Port of elk-rs `p5edges/orthogonal/hyper_edge_segment_dependency.rs`: a weighted, regular or
critical dependency `source → target` between two hyperedge segments (the source must be routed
left of the target).

`SegmentGraph` is the local arena replacing Rust's `Rc<RefCell<…>>` object graph: the segments of
one routing run (`edge_segments`, in list order) plus every dependency ever created (a removed
dependency keeps its index with `source`/`target` cleared, exactly like the detached Rust object).

Representation (flat edge pool + ORM packing):
* Dependencies live in a `DependencyTable` of chunked scalar-word columns (flat head of `2^20 - 2`
  words, then chunks of `2^16` words so large runs hold no doubling slack and never copy full
  chunks). Every packed word stays below `2^62`, i.e. an unboxed tagged `Nat`.
* Per-segment dependency lists are **not** stored as heap `Array Nat`s inside each
  `HyperEdgeSegment`. Instead, `SegmentGraph` operates in two modes:
  1. **Append-only mode (`linksBuilt = false`)**: `addDependency` only appends `ends` and `weight`
     words (16 bytes/dependency, zero segment modification, zero per-segment array allocation). The
     active dependencies of every segment appear in creation order `0 … count - 1`.
  2. **Doubly-linked pool mode (`linksBuilt = true`)**: materialized lazily on the first removal,
     reversal, or split (`ensureLinks`). Two additional chunked link columns (`outLinks`, `inLinks`,
     each packing `prevCode (31b) | nextCode (31b)`, 1-based, `0` = none) plus three flat per-segment
     arrays (`outEnds`, `inEnds`, `degs`) support O(1) append and O(1) exact Rust `Vec::swap_remove`
     (replacing a removed entry in-place with the list's tail), preserving 100% identical list order
     to `Tests.Layered.SegmentGraphRef` (verified by differential tests up to 1.1M dependencies).
* Callers outside `P5Edges.Orthogonal` that read `HyperEdgeSegment.outgoingSegmentDependencies` /
  `incomingSegmentDependencies` (such as `RoutingSlotAssigner` after `breakNonCriticalCycles`) get
  exact materialized arrays via `materializeSegmentDeps`.

`SegmentGraph.splitAt` is Java/Rust `HyperEdgeSegment.splitAt`; it is defined here because it
removes dependencies.
-/
namespace Elk.Alg.Layered.P5Edges.Orthogonal

open Elk.Graph Elk.Core.Util Elk.Alg.Layered.P5Edges.Orthogonal.Direction

/-- `HyperEdgeSegmentDependency.DependencyType`. -/
elk_enum DependencyType := regular critical

/-- `CRITICAL_DEPENDENCY_WEIGHT`. -/
def CRITICAL_DEPENDENCY_WEIGHT : Int := 1

/-- `HyperEdgeSegmentDependency`: `source`/`target` are segment indices (`none` once removed). -/
structure HyperEdgeSegmentDependency where
  /-- `dependency_type`. -/
  dependencyType : DependencyType := .regular
  /-- `source` (segment index). -/
  source : Option Nat := none
  /-- `target` (segment index). -/
  target : Option Nat := none
  /-- `weight`. -/
  weight : Int := 0
  deriving Inhabited

/-- Words in the head array of a column: `2^20 - 2`, a capacity that the doubling growth of
`Array.push` (`(capacity + 1) * 2` from `0`) reaches exactly, so a full head has no unused slack.
Below a million dependencies per routing run nothing is chunked. -/
def COLUMN_HEAD : Nat := 1048574
/-- Words per chunk after the head (`2^COLUMN_CHUNK_BITS`). -/
private def COLUMN_CHUNK : Nat := 65536
/-- `log2 COLUMN_CHUNK`. -/
private def COLUMN_CHUNK_BITS : Nat := 16
/-- `COLUMN_CHUNK - 1`. -/
private def COLUMN_CHUNK_MASK : Nat := 65535

/-- Width of a packed segment code, dep code, or degree (31 bits, `< 2^31`). -/
private def FIELD_BITS : UInt64 := 31
/-- Mask of a packed 31-bit field. -/
private def FIELD_MASK : UInt64 := 0x7FFFFFFF

/-- Packs two 31-bit values (`upper` in bits `31…61`, `lower` in bits `0…30`) into one unboxed `Nat`. -/
@[inline] def packPair (upper lower : Nat) : Nat :=
  ((upper.toUInt64 <<< FIELD_BITS) ||| lower.toUInt64).toNat

/-- Upper 31-bit field of a packed word. -/
@[inline] def upperField (word : Nat) : Nat := ((word.toUInt64 >>> FIELD_BITS) &&& FIELD_MASK).toNat

/-- Lower 31-bit field of a packed word. -/
@[inline] def lowerField (word : Nat) : Nat := (word.toUInt64 &&& FIELD_MASK).toNat

/-- `word` with its upper 31-bit field replaced by `value`. -/
@[inline] def withUpperField (word value : Nat) : Nat :=
  ((word.toUInt64 &&& ~~~(FIELD_MASK <<< FIELD_BITS)) ||| (value.toUInt64 <<< FIELD_BITS)).toNat

/-- `word` with its lower 31-bit field replaced by `value`. -/
@[inline] def withLowerField (word value : Nat) : Nat :=
  ((word.toUInt64 &&& ~~~FIELD_MASK) ||| value.toUInt64).toNat

/-- Word `d` of the column `head`/`rest` (`0` past the end). -/
@[inline] private def columnGet (head : Array Nat) (rest : Array (Array Nat)) (d : Nat) : Nat :=
  if d < COLUMN_HEAD then head[d]!
  else
    let e := d - COLUMN_HEAD
    let ci := e >>> COLUMN_CHUNK_BITS
    if h : ci < rest.size then rest[ci][e &&& COLUMN_CHUNK_MASK]! else 0

/-- `chunk.set! off v` (`@[noinline]` for in-place `Array.modify`). -/
@[noinline] private def chunkSet (off v : Nat) (chunk : Array Nat) : Array Nat := chunk.set! off v

/-- `chunk.set! off (withUpperField chunk[off]! v)` in place. -/
@[noinline] private def chunkSetUpper (off v : Nat) (chunk : Array Nat) : Array Nat :=
  chunk.set! off (withUpperField chunk[off]! v)

/-- `chunk.set! off (withLowerField chunk[off]! v)` in place. -/
@[noinline] private def chunkSetLower (off v : Nat) (chunk : Array Nat) : Array Nat :=
  chunk.set! off (withLowerField chunk[off]! v)

/-- `chunk.push v` (`@[noinline]` for in-place `Array.modify`). -/
@[noinline] private def chunkPush (v : Nat) (chunk : Array Nat) : Array Nat := chunk.push v

/-- `rest` with word `d` (`≥ COLUMN_HEAD`) replaced (no-op past the end). -/
@[inline] private def restSet (rest : Array (Array Nat)) (d v : Nat) : Array (Array Nat) :=
  let e := d - COLUMN_HEAD
  rest.modify (e >>> COLUMN_CHUNK_BITS) (chunkSet (e &&& COLUMN_CHUNK_MASK) v)

/-- `rest` with upper field of word `d` (`≥ COLUMN_HEAD`) replaced. -/
@[inline] private def restSetUpper (rest : Array (Array Nat)) (d v : Nat) : Array (Array Nat) :=
  let e := d - COLUMN_HEAD
  rest.modify (e >>> COLUMN_CHUNK_BITS) (chunkSetUpper (e &&& COLUMN_CHUNK_MASK) v)

/-- `rest` with lower field of word `d` (`≥ COLUMN_HEAD`) replaced. -/
@[inline] private def restSetLower (rest : Array (Array Nat)) (d v : Nat) : Array (Array Nat) :=
  let e := d - COLUMN_HEAD
  rest.modify (e >>> COLUMN_CHUNK_BITS) (chunkSetLower (e &&& COLUMN_CHUNK_MASK) v)

/-- `rest` with word number `count` (`≥ COLUMN_HEAD`) appended. -/
@[inline] private def restPush (rest : Array (Array Nat)) (count v : Nat) : Array (Array Nat) :=
  if (count - COLUMN_HEAD) &&& COLUMN_CHUNK_MASK == 0 then rest.push ((Array.emptyWithCapacity COLUMN_CHUNK).push v)
  else rest.modify (rest.size - 1) (chunkPush v)

/-- The dependency records of a `SegmentGraph` (flat edge pool; no Java/Rust counterpart):
`ends` and `weights` are always populated (`16` bytes/dependency in append-only mode); `outLinks`
and `inLinks` (`prevCode | nextCode`) are populated lazily when `SegmentGraph.linksBuilt` becomes
`true`. Each column uses a flat `head` up to `COLUMN_HEAD` followed by `COLUMN_CHUNK`-word chunks. -/
structure DependencyTable where
  /-- Ends words `0 … COLUMN_HEAD - 1`: `sourceCode (31b) | targetCode (31b)`. -/
  endsHead : Array Nat := #[]
  /-- Further ends words, in chunks. -/
  endsRest : Array (Array Nat) := #[]
  /-- Weight words `0 … COLUMN_HEAD - 1`: `(zigzag(weight) << 1) | critical`. -/
  weightsHead : Array Nat := #[]
  /-- Further weight words, in chunks. -/
  weightsRest : Array (Array Nat) := #[]
  /-- Outgoing link words `0 … COLUMN_HEAD - 1`: `outPrevCode (31b) | outNextCode (31b)`. -/
  outLinksHead : Array Nat := #[]
  /-- Further outgoing link words, in chunks. -/
  outLinksRest : Array (Array Nat) := #[]
  /-- Incoming link words `0 … COLUMN_HEAD - 1`: `inPrevCode (31b) | inNextCode (31b)`. -/
  inLinksHead : Array Nat := #[]
  /-- Further incoming link words, in chunks. -/
  inLinksRest : Array (Array Nat) := #[]
  /-- Number of dependencies. -/
  count : Nat := 0
  deriving Inhabited

namespace DependencyTable

/-- Ends word of dependency `d`. -/
@[inline] def endsWord (t : DependencyTable) (d : Nat) : Nat := columnGet t.endsHead t.endsRest d

/-- Weight word of dependency `d`. -/
@[inline] def weightWord (t : DependencyTable) (d : Nat) : Nat := columnGet t.weightsHead t.weightsRest d

/-- Outgoing link word (`outPrevCode | outNextCode`) of dependency `d`. -/
@[inline] def outLinksWord (t : DependencyTable) (d : Nat) : Nat := columnGet t.outLinksHead t.outLinksRest d

/-- Incoming link word (`inPrevCode | inNextCode`) of dependency `d`. -/
@[inline] def inLinksWord (t : DependencyTable) (d : Nat) : Nat := columnGet t.inLinksHead t.inLinksRest d

/-! All column mutators branch on `d < COLUMN_HEAD` *outside* the constructor matches (and keep
each branch `@[noinline]`) so the compiler reuses `t` and its arrays in place (PLAN §7.1 #13, #26). -/

@[noinline] private def setEndsHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh.set! d v, er, wh, wr, olh, olr, ilh, ilr, count⟩

@[noinline] private def setEndsRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, restSet er d v, wh, wr, olh, olr, ilh, ilr, count⟩

/-- Replaces the ends word of dependency `d`. -/
@[inline] def setEnds (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setEndsHead t d v else setEndsRest t d v

@[noinline] private def setSourceHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withUpperField eh[d]! v
    ⟨eh.set! d w, er, wh, wr, olh, olr, ilh, ilr, count⟩

@[noinline] private def setSourceRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, restSetUpper er d v, wh, wr, olh, olr, ilh, ilr, count⟩

/-- Replaces the source code (upper field of ends word) of dependency `d`. -/
@[inline] def setSource (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setSourceHead t d v else setSourceRest t d v

@[noinline] private def setTargetHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withLowerField eh[d]! v
    ⟨eh.set! d w, er, wh, wr, olh, olr, ilh, ilr, count⟩

@[noinline] private def setTargetRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, restSetLower er d v, wh, wr, olh, olr, ilh, ilr, count⟩

/-- Replaces the target code (lower field of ends word) of dependency `d`. -/
@[inline] def setTarget (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setTargetHead t d v else setTargetRest t d v

@[noinline] private def setOutLinksHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh.set! d v, olr, ilh, ilr, count⟩

@[noinline] private def setOutLinksRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, restSet olr d v, ilh, ilr, count⟩

/-- Replaces the outgoing link word of dependency `d`. -/
@[inline] def setOutLinks (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setOutLinksHead t d v else setOutLinksRest t d v

@[noinline] private def setOutPrevHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withUpperField olh[d]! v
    ⟨eh, er, wh, wr, olh.set! d w, olr, ilh, ilr, count⟩

@[noinline] private def setOutPrevRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, restSetUpper olr d v, ilh, ilr, count⟩

/-- Replaces `outPrev` (upper field of outgoing link word) of dependency `d`. -/
@[inline] def setOutPrev (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setOutPrevHead t d v else setOutPrevRest t d v

@[noinline] private def setOutNextHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withLowerField olh[d]! v
    ⟨eh, er, wh, wr, olh.set! d w, olr, ilh, ilr, count⟩

@[noinline] private def setOutNextRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, restSetLower olr d v, ilh, ilr, count⟩

/-- Replaces `outNext` (lower field of outgoing link word) of dependency `d`. -/
@[inline] def setOutNext (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setOutNextHead t d v else setOutNextRest t d v

@[noinline] private def setInLinksHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, olr, ilh.set! d v, ilr, count⟩

@[noinline] private def setInLinksRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, olr, ilh, restSet ilr d v, count⟩

/-- Replaces the incoming link word of dependency `d`. -/
@[inline] def setInLinks (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setInLinksHead t d v else setInLinksRest t d v

@[noinline] private def setInPrevHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withUpperField ilh[d]! v
    ⟨eh, er, wh, wr, olh, olr, ilh.set! d w, ilr, count⟩

@[noinline] private def setInPrevRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, olr, ilh, restSetUpper ilr d v, count⟩

/-- Replaces `inPrev` (upper field of incoming link word) of dependency `d`. -/
@[inline] def setInPrev (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setInPrevHead t d v else setInPrevRest t d v

@[noinline] private def setInNextHead (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    let w := withLowerField ilh[d]! v
    ⟨eh, er, wh, wr, olh, olr, ilh.set! d w, ilr, count⟩

@[noinline] private def setInNextRest (t : DependencyTable) (d v : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ => ⟨eh, er, wh, wr, olh, olr, ilh, restSetLower ilr d v, count⟩

/-- Replaces `inNext` (lower field of incoming link word) of dependency `d`. -/
@[inline] def setInNext (t : DependencyTable) (d v : Nat) : DependencyTable :=
  if d < COLUMN_HEAD then setInNextHead t d v else setInNextRest t d v

@[noinline] private def pushUnlinkedHead (t : DependencyTable) (endsWord weightWord : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    ⟨eh.push endsWord, er, wh.push weightWord, wr, olh, olr, ilh, ilr, count + 1⟩

@[noinline] private def pushUnlinkedRest (t : DependencyTable) (endsWord weightWord : Nat) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    ⟨eh, restPush er count endsWord, wh, restPush wr count weightWord, olh, olr, ilh, ilr, count + 1⟩

/-- Appends a dependency in append-only mode (`linksBuilt = false`): writes `ends` and `weights` only. -/
@[inline] def pushUnlinked (t : DependencyTable) (endsWord weightWord : Nat) : DependencyTable :=
  if t.count < COLUMN_HEAD then pushUnlinkedHead t endsWord weightWord
  else pushUnlinkedRest t endsWord weightWord

@[noinline] private def pushLinkedHead (t : DependencyTable) (endsWord weightWord outLink inLink : Nat) :
    DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    ⟨eh.push endsWord, er, wh.push weightWord, wr, olh.push outLink, olr, ilh.push inLink, ilr, count + 1⟩

@[noinline] private def pushLinkedRest (t : DependencyTable) (endsWord weightWord outLink inLink : Nat) :
    DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩ =>
    ⟨eh, restPush er count endsWord, wh, restPush wr count weightWord,
      olh, restPush olr count outLink, ilh, restPush ilr count inLink, count + 1⟩

/-- Appends a dependency in linked mode (`linksBuilt = true`). -/
@[inline] def pushLinked (t : DependencyTable) (endsWord weightWord outLink inLink : Nat) : DependencyTable :=
  if t.count < COLUMN_HEAD then pushLinkedHead t endsWord weightWord outLink inLink
  else pushLinkedRest t endsWord weightWord outLink inLink

/-- Installs freshly built link columns onto `t` (reusing `t` in place). -/
@[noinline] def installLinks (t : DependencyTable) (olh : Array Nat) (olr : Array (Array Nat))
    (ilh : Array Nat) (ilr : Array (Array Nat)) : DependencyTable :=
  match t with
  | ⟨eh, er, wh, wr, _, _, _, _, count⟩ => ⟨eh, er, wh, wr, olh, olr, ilh, ilr, count⟩

end DependencyTable

/-- Weight word of a dependency: the `CRITICAL` flag in bit 0 and above it the zigzag code of the
weight (`2w` for `w ≥ 0`, `-2w - 1` below). -/
@[inline] def packWeight (critical : Bool) (w : Int) : Nat :=
  let zigzag := match w with
    | .ofNat n => 2 * n
    | .negSucc n => 2 * n + 1
  2 * zigzag + (if critical then 1 else 0)

/-- Weight word for a non-negative `UInt64` weight (`< 2^60`), avoiding `Int` dispatch. -/
@[inline] def packWeightU64 (critical : Bool) (w : UInt64) : Nat :=
  ((w <<< 2) ||| (if critical then 1 else 0)).toNat

/-- The weight of a weight word. -/
@[inline] def weightOfWord (word : Nat) : Int :=
  let zigzag := word >>> 1
  if zigzag &&& 1 == 0 then .ofNat (zigzag >>> 1) else .negSucc (zigzag >>> 1)

/-- The hyperedge segments of one routing run and their dependencies (see the module doc). -/
structure SegmentGraph where
  /-- Rust `edge_segments` (index = position in the list). -/
  segments : Array HyperEdgeSegment := #[]
  /-- Flat column-wise dependency records (`ends`, `weights`, and lazy doubly-linked `outLinks`/`inLinks`). -/
  deps : DependencyTable := {}
  /-- Whether per-segment doubly-linked adjacency lists are built and maintained. -/
  linksBuilt : Bool := false
  /-- Packed `(outHeadCode << 31) | outTailCode` per segment (1-based dep index, `0` = empty); used when `linksBuilt`. -/
  outEnds : Array Nat := #[]
  /-- Packed `(inHeadCode << 31) | inTailCode` per segment (1-based dep index, `0` = empty); used when `linksBuilt`. -/
  inEnds : Array Nat := #[]
  /-- Packed `(outDeg << 31) | inDeg` per segment; used when `linksBuilt`. -/
  degs : Array Nat := #[]
  deriving Inhabited

namespace SegmentGraph

/-- The segment with index `i`. -/
@[inline] def segment (g : SegmentGraph) (i : Nat) : HyperEdgeSegment := g.segments[i]!

/-- Number of dependencies created so far. -/
@[inline] def dependencyCount (g : SegmentGraph) : Nat := g.deps.count

/-- Encoded source of dependency `d` (segment index `+ 1`, `0` = none). -/
@[inline] def depSourceCode (g : SegmentGraph) (d : Nat) : Nat := upperField (g.deps.endsWord d)

/-- Encoded target of dependency `d` (segment index `+ 1`, `0` = none). -/
@[inline] def depTargetCode (g : SegmentGraph) (d : Nat) : Nat := lowerField (g.deps.endsWord d)

/-- Weight of dependency `d`. -/
@[inline] def depWeight (g : SegmentGraph) (d : Nat) : Int := weightOfWord (g.deps.weightWord d)

/-- Whether dependency `d` is critical. -/
@[inline] def depIsCritical (g : SegmentGraph) (d : Nat) : Bool := (g.deps.weightWord d).toUInt64 &&& 1 != 0

/-- Decodes an encoded segment (`depSourceCode`/`depTargetCode`). -/
@[inline] def decodeSegment (code : Nat) : Option Nat :=
  match code with
  | 0 => none
  | i + 1 => some i

/-- The dependency with index `d`. -/
def dependency (g : SegmentGraph) (d : Nat) : HyperEdgeSegmentDependency :=
  { dependencyType := if g.depIsCritical d then .critical else .regular
    source := decodeSegment (g.depSourceCode d)
    target := decodeSegment (g.depTargetCode d)
    weight := g.depWeight d }

/-- All dependencies created so far (index = creation order). -/
def dependencies (g : SegmentGraph) : Array HyperEdgeSegmentDependency :=
  (Array.range g.dependencyCount).map g.dependency

/-- Updates segment `i` in place (a no-op for an invalid index). The update is only performed in
place when `f` is not inlined (see `HyperEdgeSegment.setCycleData`). -/
@[inline] def modifySegment (g : SegmentGraph) (i : Nat) (f : HyperEdgeSegment → HyperEdgeSegment) : SegmentGraph :=
  { g with segments := g.segments.modifyIn i f }

@[noinline] private def pushSegmentUnlinked (g : SegmentGraph) (s : HyperEdgeSegment) : SegmentGraph :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    ⟨segments.push s, deps, linksBuilt, outEnds, inEnds, degs⟩

@[noinline] private def pushSegmentLinked (g : SegmentGraph) (s : HyperEdgeSegment) : SegmentGraph :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    ⟨segments.push s, deps, linksBuilt, outEnds.push 0, inEnds.push 0, degs.push 0⟩

/-- Appends a segment (Rust `edge_segments.push(segment)`); its index is the previous number of
segments. -/
def pushSegment (g : SegmentGraph) (s : HyperEdgeSegment) : SegmentGraph :=
  if !g.linksBuilt then pushSegmentUnlinked g s else pushSegmentLinked g s

/-- Appends a segment (Rust `edge_segments.push(segment)`), returning its index. -/
def addSegment (g : SegmentGraph) (s : HyperEdgeSegment) : SegmentGraph × Nat :=
  (g.pushSegment s, g.segments.size)

/-- Outgoing degree of segment `i` when `linksBuilt = true`. -/
@[inline] def outgoingDegreeLinked (g : SegmentGraph) (i : Nat) : Nat :=
  if h : i < g.degs.size then upperField g.degs[i] else 0

/-- Incoming degree of segment `i` when `linksBuilt = true`. -/
@[inline] def incomingDegreeLinked (g : SegmentGraph) (i : Nat) : Nat :=
  if h : i < g.degs.size then lowerField g.degs[i] else 0

/-- 1-based head dependency code of segment `i`'s outgoing list when `linksBuilt = true` (`0` = empty). -/
@[inline] def outHeadCode (g : SegmentGraph) (i : Nat) : Nat :=
  if h : i < g.outEnds.size then upperField g.outEnds[i] else 0

/-- 1-based head dependency code of segment `i`'s incoming list when `linksBuilt = true` (`0` = empty). -/
@[inline] def inHeadCode (g : SegmentGraph) (i : Nat) : Nat :=
  if h : i < g.inEnds.size then upperField g.inEnds[i] else 0

/-- 1-based next dependency code in the outgoing list after `d` (`0` = end). -/
@[inline] def depOutNextCode (g : SegmentGraph) (d : Nat) : Nat := lowerField (g.deps.outLinksWord d)

/-- 1-based next dependency code in the incoming list after `d` (`0` = end). -/
@[inline] def depInNextCode (g : SegmentGraph) (d : Nat) : Nat := lowerField (g.deps.inLinksWord d)

/-! ### Lazy link materialization (`ensureLinks`) -/

/-- Helper state for one link column (`head`/`rest`) during `ensureLinks`. -/
private structure LinkCol where
  head : Array Nat
  rest : Array (Array Nat)
  deriving Inhabited

@[noinline] private def LinkCol.pushHead (c : LinkCol) (v : Nat) : LinkCol :=
  match c with | ⟨h, r⟩ => ⟨h.push v, r⟩

@[noinline] private def LinkCol.pushRest (c : LinkCol) (idx v : Nat) : LinkCol :=
  match c with | ⟨h, r⟩ => ⟨h, restPush r idx v⟩

@[inline] private def LinkCol.push (c : LinkCol) (idx v : Nat) : LinkCol :=
  if idx < COLUMN_HEAD then c.pushHead v else c.pushRest idx v

@[noinline] private def LinkCol.setNextHead (c : LinkCol) (d v : Nat) : LinkCol :=
  match c with
  | ⟨h, r⟩ =>
    let w := withLowerField h[d]! v
    ⟨h.set! d w, r⟩

@[noinline] private def LinkCol.setNextRest (c : LinkCol) (d v : Nat) : LinkCol :=
  match c with | ⟨h, r⟩ => ⟨h, restSetLower r d v⟩

@[inline] private def LinkCol.setNext (c : LinkCol) (d v : Nat) : LinkCol :=
  if d < COLUMN_HEAD then c.setNextHead d v else c.setNextRest d v

@[inline] private def incOutDeg (degs : Array Nat) (i : Nat) : Array Nat :=
  let w := degs[i]!
  degs.set! i (packPair (upperField w + 1) (lowerField w))

@[inline] private def decOutDeg (degs : Array Nat) (i : Nat) : Array Nat :=
  let w := degs[i]!
  degs.set! i (packPair (upperField w - 1) (lowerField w))

@[inline] private def incInDeg (degs : Array Nat) (i : Nat) : Array Nat :=
  let w := degs[i]!
  degs.set! i (packPair (upperField w) (lowerField w + 1))

@[inline] private def decInDeg (degs : Array Nat) (i : Nat) : Array Nat :=
  let w := degs[i]!
  degs.set! i (packPair (upperField w) (lowerField w - 1))

private structure BuiltLinks where
  outCol : LinkCol
  inCol : LinkCol
  outEnds : Array Nat
  inEnds : Array Nat
  degs : Array Nat
  deriving Inhabited

private partial def buildLinksLoop (endsHead : Array Nat) (endsRest : Array (Array Nat)) (n m d : Nat)
    (outCol inCol : LinkCol) (outEnds inEnds degs : Array Nat) : BuiltLinks :=
  if d < m then
    let eWord := columnGet endsHead endsRest d
    let sCode := upperField eWord
    let tCode := lowerField eWord
    let dCode := d + 1
    let (outCol, outEnds, degs) :=
      if sCode != 0 && sCode - 1 < n then
        let s := sCode - 1
        let oe := outEnds[s]!
        let oHead := upperField oe
        let oTail := lowerField oe
        let outCol := if oTail != 0 then outCol.setNext (oTail - 1) dCode else outCol
        let outCol := outCol.push d (packPair oTail 0)
        let newOE := if oTail == 0 then packPair dCode dCode else packPair oHead dCode
        (outCol, outEnds.set! s newOE, incOutDeg degs s)
      else (outCol.push d 0, outEnds, degs)
    let (inCol, inEnds, degs) :=
      if tCode != 0 && tCode - 1 < n then
        let t := tCode - 1
        let ie := inEnds[t]!
        let iHead := upperField ie
        let iTail := lowerField ie
        let inCol := if iTail != 0 then inCol.setNext (iTail - 1) dCode else inCol
        let inCol := inCol.push d (packPair iTail 0)
        let newIE := if iTail == 0 then packPair dCode dCode else packPair iHead dCode
        (inCol, inEnds.set! t newIE, incInDeg degs t)
      else (inCol.push d 0, inEnds, degs)
    buildLinksLoop endsHead endsRest n m (d + 1) outCol inCol outEnds inEnds degs
  else ⟨outCol, inCol, outEnds, inEnds, degs⟩

@[noinline] private def buildLinksInto (g : SegmentGraph) : SegmentGraph :=
  let n := g.segments.size
  let m := g.deps.count
  let headCap := min m COLUMN_HEAD
  let ⟨outCol, inCol, outEnds, inEnds, degs⟩ :=
    buildLinksLoop g.deps.endsHead g.deps.endsRest n m 0
      ⟨Array.emptyWithCapacity headCap, #[]⟩ ⟨Array.emptyWithCapacity headCap, #[]⟩
      (Array.replicate n 0) (Array.replicate n 0) (Array.replicate n 0)
  match g with
  | ⟨segments, deps, _, _, _, _⟩ =>
    ⟨segments, deps.installLinks outCol.head outCol.rest inCol.head inCol.rest, true, outEnds, inEnds, degs⟩

/-- Materializes the doubly-linked adjacency lists if the graph is still in append-only mode.
No-op when `linksBuilt` is already `true`. -/
@[inline] def ensureLinks (g : SegmentGraph) : SegmentGraph :=
  if g.linksBuilt then g else buildLinksInto g

/-! ### Dependency list traversal & materialization -/

private partial def collectOutLinked (deps : DependencyTable) (code : Nat) (acc : Array Nat) : Array Nat :=
  if code == 0 then acc
  else
    let d := code - 1
    collectOutLinked deps (lowerField (deps.outLinksWord d)) (acc.push d)

private partial def collectInLinked (deps : DependencyTable) (code : Nat) (acc : Array Nat) : Array Nat :=
  if code == 0 then acc
  else
    let d := code - 1
    collectInLinked deps (lowerField (deps.inLinksWord d)) (acc.push d)

private partial def collectOutUnlinked (endsHead : Array Nat) (endsRest : Array (Array Nat))
    (targetCode m d : Nat) (acc : Array Nat) : Array Nat :=
  if d < m then
    let acc := if upperField (columnGet endsHead endsRest d) == targetCode then acc.push d else acc
    collectOutUnlinked endsHead endsRest targetCode m (d + 1) acc
  else acc

private partial def collectInUnlinked (endsHead : Array Nat) (endsRest : Array (Array Nat))
    (targetCode m d : Nat) (acc : Array Nat) : Array Nat :=
  if d < m then
    let acc := if lowerField (columnGet endsHead endsRest d) == targetCode then acc.push d else acc
    collectInUnlinked endsHead endsRest targetCode m (d + 1) acc
  else acc

/-- Outgoing dependency indices of segment `i`, in exact list order. -/
def outgoingDeps (g : SegmentGraph) (i : Nat) : Array Nat :=
  if i >= g.segments.size then #[]
  else if g.linksBuilt then
    collectOutLinked g.deps (g.outHeadCode i) (Array.emptyWithCapacity (g.outgoingDegreeLinked i))
  else
    collectOutUnlinked g.deps.endsHead g.deps.endsRest (i + 1) g.deps.count 0 #[]

/-- Incoming dependency indices of segment `i`, in exact list order. -/
def incomingDeps (g : SegmentGraph) (i : Nat) : Array Nat :=
  if i >= g.segments.size then #[]
  else if g.linksBuilt then
    collectInLinked g.deps (g.inHeadCode i) (Array.emptyWithCapacity (g.incomingDegreeLinked i))
  else
    collectInUnlinked g.deps.endsHead g.deps.endsRest (i + 1) g.deps.count 0 #[]

@[noinline] private def pushToList (v : Nat) (arr : Array Nat) : Array Nat := arr.push v

private partial def scatterUnlinkedLists (endsHead : Array Nat) (endsRest : Array (Array Nat))
    (n m d : Nat) (outs ins : Array (Array Nat)) : Array (Array Nat) × Array (Array Nat) :=
  if d < m then
    let eWord := columnGet endsHead endsRest d
    let sCode := upperField eWord
    let tCode := lowerField eWord
    let outs := if sCode != 0 && sCode - 1 < n then outs.modify (sCode - 1) (pushToList d) else outs
    let ins := if tCode != 0 && tCode - 1 < n then ins.modify (tCode - 1) (pushToList d) else ins
    scatterUnlinkedLists endsHead endsRest n m (d + 1) outs ins
  else (outs, ins)

/-- Outgoing and incoming dependency lists of all segments in one O(n + m) pass (exact list order). -/
def allOutgoingIncomingDeps (g : SegmentGraph) : Array (Array Nat) × Array (Array Nat) :=
  let n := g.segments.size
  if g.linksBuilt then
    let outs := (Array.range n).map fun i => g.outgoingDeps i
    let ins := (Array.range n).map fun i => g.incomingDeps i
    (outs, ins)
  else
    scatterUnlinkedLists g.deps.endsHead g.deps.endsRest n g.deps.count 0
      (Array.replicate n #[]) (Array.replicate n #[])

private partial def writeMaterializedDeps (segments : Array HyperEdgeSegment)
    (outs ins : Array (Array Nat)) (i : Nat) : Array HyperEdgeSegment :=
  if i < segments.size then
    writeMaterializedDeps
      (segments.modify i (HyperEdgeSegment.setDependencies outs[i]! ins[i]!)) outs ins (i + 1)
  else segments

/-- Populates `HyperEdgeSegment.outgoingSegmentDependencies` and `incomingSegmentDependencies`
on every segment from the flat pool. Used by external callers (`RoutingSlotAssigner`) that inspect
the segment fields directly. -/
def materializeSegmentDeps (g : SegmentGraph) : SegmentGraph :=
  let (outs, ins) := g.allOutgoingIncomingDeps
  { g with segments := writeMaterializedDeps g.segments outs ins 0 }

/-! ### In-place graph mutations -/

@[noinline] private def addDependencyUnlinked (g : SegmentGraph) (endsWord weightWord : Nat) : SegmentGraph :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    ⟨segments, deps.pushUnlinked endsWord weightWord, linksBuilt, outEnds, inEnds, degs⟩

@[noinline] private def addDependencyLinked (g : SegmentGraph) (source target endsWord weightWord : Nat) :
    SegmentGraph :=
  let n := g.segments.size
  let d := g.deps.count
  let dCode := d + 1
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    let (deps, outEnds, degs, outLink) :=
      if source < n then
        let oe := outEnds[source]!
        let oHead := upperField oe
        let oTail := lowerField oe
        let deps := if oTail != 0 then deps.setOutNext (oTail - 1) dCode else deps
        let newOE := if oTail == 0 then packPair dCode dCode else packPair oHead dCode
        (deps, outEnds.set! source newOE, incOutDeg degs source, packPair oTail 0)
      else (deps, outEnds, degs, 0)
    let (deps, inEnds, degs, inLink) :=
      if target < n then
        let ie := inEnds[target]!
        let iHead := upperField ie
        let iTail := lowerField ie
        let deps := if iTail != 0 then deps.setInNext (iTail - 1) dCode else deps
        let newIE := if iTail == 0 then packPair dCode dCode else packPair iHead dCode
        (deps, inEnds.set! target newIE, incInDeg degs target, packPair iTail 0)
      else (deps, inEnds, degs, 0)
    ⟨segments, deps.pushLinked endsWord weightWord outLink inLink, linksBuilt, outEnds, inEnds, degs⟩

/-- `HyperEdgeSegmentDependency::new(type, weight)` followed by `set_source(source)` and
`set_target(target)`: appends the dependency to `source`'s outgoing and `target`'s incoming list.
Its index is the previous `dependencyCount`. -/
def addDependency (g : SegmentGraph) (critical : Bool) (source target : Nat) (weight : Int) : SegmentGraph :=
  let endsWord := packPair (source + 1) (target + 1)
  let weightWord := packWeight critical weight
  if !g.linksBuilt then addDependencyUnlinked g endsWord weightWord
  else addDependencyLinked g source target endsWord weightWord

/-- Specialization of `addDependency` for non-negative `UInt64` weight (`< 2^60`), avoiding `Int` dispatch. -/
@[inline] def addDependencyU64 (g : SegmentGraph) (critical : Bool) (source target : Nat) (weight : UInt64) :
    SegmentGraph :=
  let endsWord := packPair (source + 1) (target + 1)
  let weightWord := packWeightU64 critical weight
  if !g.linksBuilt then addDependencyUnlinked g endsWord weightWord
  else addDependencyLinked g source target endsWord weightWord

/-- Installs freshly built flat `endsHead` and `weightsHead` arrays onto an unlinked graph
(used by `OrthogonalRoutingGenerator.createDependenciesRows` to avoid per-dependency struct
threading while within `COLUMN_HEAD`). -/
@[noinline] def installFlatHeads (g : SegmentGraph) (endsHead weightsHead : Array Nat) : SegmentGraph :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    ⟨segments, ⟨endsHead, deps.endsRest, weightsHead, deps.weightsRest, deps.outLinksHead, deps.outLinksRest,
      deps.inLinksHead, deps.inLinksRest, endsHead.size⟩, linksBuilt, outEnds, inEnds, degs⟩

/-- Moves `endsHead` and `weightsHead` out of an unlinked graph with unique ownership (clearing
`g.deps`), so the fused `routeEdges` cycle-break + numbering pass can mutate `endsHead` in place
without copying. -/
@[noinline] def takeFlatHeads (g : SegmentGraph) : SegmentGraph × Array Nat × Array Nat :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    match deps with
    | ⟨eh, _, wh, _, _, _, _, _, _⟩ =>
      (⟨segments, {}, linksBuilt, outEnds, inEnds, degs⟩, eh, wh)

/-- Moves all flat dependency columns (`endsHead`, `endsRest`, `weightsHead`, `weightsRest`) out of
an unlinked graph with unique ownership (clearing `g.deps`), so the fused chunked cycle-break +
numbering pass can mutate every chunk in place without copying. -/
@[noinline] def takeFlatAll (g : SegmentGraph) :
    SegmentGraph × Array Nat × Array (Array Nat) × Array Nat × Array (Array Nat) :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    match deps with
    | ⟨eh, er, wh, wr, _, _, _, _, _⟩ =>
      (⟨segments, {}, linksBuilt, outEnds, inEnds, degs⟩, eh, er, wh, wr)

/-- `createAndAddRegular(source, target, weight)`: a regular dependency (index returned). -/
def createAndAddRegular (g : SegmentGraph) (source target : Nat) (weight : Int) : SegmentGraph × Nat :=
  (g.addDependency false source target weight, g.dependencyCount)

/-- `createAndAddCritical(source, target)`: a critical dependency of weight `CRITICAL_DEPENDENCY_WEIGHT`
(index returned). -/
def createAndAddCritical (g : SegmentGraph) (source target : Nat) : SegmentGraph × Nat :=
  (g.addDependency true source target CRITICAL_DEPENDENCY_WEIGHT, g.dependencyCount)

@[noinline] private def swapRemoveOutgoingLinked (g : SegmentGraph) (i d : Nat) : SegmentGraph :=
  let n := g.segments.size
  let m := g.deps.count
  if i >= n || d >= m then g
  else
    let dCode := d + 1
    let oe := g.outEnds[i]!
    let oHead := upperField oe
    let oTail := lowerField oe
    let dLinks := g.deps.outLinksWord d
    let dPrev := upperField dLinks
    let dNext := lowerField dLinks
    if oHead == 0 || g.depSourceCode d != i + 1 || (oHead != dCode && dPrev == 0) then g
    else
      match g with
      | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
        if oTail == dCode then
          if dPrev == 0 then
            ⟨segments, deps.setOutLinks d 0, linksBuilt, outEnds.set! i 0, inEnds, decOutDeg degs i⟩
          else
            let deps := (deps.setOutNext (dPrev - 1) 0).setOutLinks d 0
            ⟨segments, deps, linksBuilt, outEnds.set! i (packPair oHead dPrev), inEnds, decOutDeg degs i⟩
        else
          let t := oTail - 1
          if dNext == oTail then
            let deps := deps.setOutLinks t (packPair dPrev 0)
            let deps := if dPrev != 0 then deps.setOutNext (dPrev - 1) oTail else deps
            let deps := deps.setOutLinks d 0
            let outEnds := if dPrev == 0 then outEnds.set! i (packPair oTail oTail) else outEnds
            ⟨segments, deps, linksBuilt, outEnds, inEnds, decOutDeg degs i⟩
          else
            let tPrev := upperField (deps.outLinksWord t)
            let deps := deps.setOutNext (tPrev - 1) 0
            let deps := deps.setOutLinks t (packPair dPrev dNext)
            let deps := if dPrev != 0 then deps.setOutNext (dPrev - 1) oTail else deps
            let deps := deps.setOutPrev (dNext - 1) oTail
            let deps := deps.setOutLinks d 0
            let newHead := if dPrev == 0 then oTail else oHead
            ⟨segments, deps, linksBuilt, outEnds.set! i (packPair newHead tPrev), inEnds, decOutDeg degs i⟩

@[noinline] private def swapRemoveIncomingLinked (g : SegmentGraph) (i d : Nat) : SegmentGraph :=
  let n := g.segments.size
  let m := g.deps.count
  if i >= n || d >= m then g
  else
    let dCode := d + 1
    let ie := g.inEnds[i]!
    let iHead := upperField ie
    let iTail := lowerField ie
    let dLinks := g.deps.inLinksWord d
    let dPrev := upperField dLinks
    let dNext := lowerField dLinks
    if iHead == 0 || g.depTargetCode d != i + 1 || (iHead != dCode && dPrev == 0) then g
    else
      match g with
      | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
        if iTail == dCode then
          if dPrev == 0 then
            ⟨segments, deps.setInLinks d 0, linksBuilt, outEnds, inEnds.set! i 0, decInDeg degs i⟩
          else
            let deps := (deps.setInNext (dPrev - 1) 0).setInLinks d 0
            ⟨segments, deps, linksBuilt, outEnds, inEnds.set! i (packPair iHead dPrev), decInDeg degs i⟩
        else
          let t := iTail - 1
          if dNext == iTail then
            let deps := deps.setInLinks t (packPair dPrev 0)
            let deps := if dPrev != 0 then deps.setInNext (dPrev - 1) iTail else deps
            let deps := deps.setInLinks d 0
            let inEnds := if dPrev == 0 then inEnds.set! i (packPair iTail iTail) else inEnds
            ⟨segments, deps, linksBuilt, outEnds, inEnds, decInDeg degs i⟩
          else
            let tPrev := upperField (deps.inLinksWord t)
            let deps := deps.setInNext (tPrev - 1) 0
            let deps := deps.setInLinks t (packPair dPrev dNext)
            let deps := if dPrev != 0 then deps.setInNext (dPrev - 1) iTail else deps
            let deps := deps.setInPrev (dNext - 1) iTail
            let deps := deps.setInLinks d 0
            let newHead := if dPrev == 0 then iTail else iHead
            ⟨segments, deps, linksBuilt, outEnds, inEnds.set! i (packPair newHead tPrev), decInDeg degs i⟩

/-- `remove_outgoing_dependency(dep)` on segment `i`: O(1) exact Rust `swap_remove` semantics on the
doubly-linked pool (no-op when absent). -/
def removeOutgoingDependency (g : SegmentGraph) (i d : Nat) : SegmentGraph :=
  swapRemoveOutgoingLinked g.ensureLinks i d

/-- `remove_incoming_dependency(dep)` on segment `i` (see `removeOutgoingDependency`). -/
def removeIncomingDependency (g : SegmentGraph) (i d : Nat) : SegmentGraph :=
  swapRemoveIncomingLinked g.ensureLinks i d

@[noinline] private def setEndsWordIn (g : SegmentGraph) (d word : Nat) : SegmentGraph :=
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    ⟨segments, deps.setEnds d word, linksBuilt, outEnds, inEnds, degs⟩

@[noinline] private def attachSourceLinked (g : SegmentGraph) (d s : Nat) : SegmentGraph :=
  let n := g.segments.size
  let dCode := d + 1
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    let deps := deps.setSource d (s + 1)
    if s < n then
      let oe := outEnds[s]!
      let oHead := upperField oe
      let oTail := lowerField oe
      let deps := if oTail != 0 then deps.setOutNext (oTail - 1) dCode else deps
      let deps := deps.setOutLinks d (packPair oTail 0)
      let newOE := if oTail == 0 then packPair dCode dCode else packPair oHead dCode
      ⟨segments, deps, linksBuilt, outEnds.set! s newOE, inEnds, incOutDeg degs s⟩
    else ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩

@[noinline] private def attachTargetLinked (g : SegmentGraph) (d t : Nat) : SegmentGraph :=
  let n := g.segments.size
  let dCode := d + 1
  match g with
  | ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩ =>
    let deps := deps.setTarget d (t + 1)
    if t < n then
      let ie := inEnds[t]!
      let iHead := upperField ie
      let iTail := lowerField ie
      let deps := if iTail != 0 then deps.setInNext (iTail - 1) dCode else deps
      let deps := deps.setInLinks d (packPair iTail 0)
      let newIE := if iTail == 0 then packPair dCode dCode else packPair iHead dCode
      ⟨segments, deps, linksBuilt, outEnds, inEnds.set! t newIE, incInDeg degs t⟩
    else ⟨segments, deps, linksBuilt, outEnds, inEnds, degs⟩

/-- `HyperEdgeSegmentDependency.remove()`: detaches the dependency from both segments. -/
def removeDependency (g : SegmentGraph) (d : Nat) : SegmentGraph :=
  let g := g.ensureLinks
  let sourceCode := g.depSourceCode d
  let targetCode := g.depTargetCode d
  let g := if sourceCode != 0 then swapRemoveOutgoingLinked g (sourceCode - 1) d else g
  let g := if targetCode != 0 then swapRemoveIncomingLinked g (targetCode - 1) d else g
  setEndsWordIn g d 0

/-- `HyperEdgeSegmentDependency.reverse()`: swaps source and target (removed from the old lists,
appended to the new ones: first the old target's outgoing, then the old source's incoming list). -/
def reverseDependency (g : SegmentGraph) (d : Nat) : SegmentGraph :=
  let g := g.ensureLinks
  let sourceCode := g.depSourceCode d
  let targetCode := g.depTargetCode d
  let g := if sourceCode != 0 then swapRemoveOutgoingLinked g (sourceCode - 1) d else g
  let g := if targetCode != 0 then swapRemoveIncomingLinked g (targetCode - 1) d else g
  let g := setEndsWordIn g d (packPair targetCode sourceCode)
  let g := if targetCode != 0 then attachSourceLinked g d (targetCode - 1) else g
  if sourceCode != 0 then attachTargetLinked g d (sourceCode - 1) else g

/-- Detaches dependency `d` without building links when in append-only mode (for order-independent
post-processing such as `topologicalNumbering` inside `routeEdges`). -/
@[inline] def removeDependencyFast (g : SegmentGraph) (d : Nat) : SegmentGraph :=
  if !g.linksBuilt then setEndsWordIn g d 0 else g.removeDependency d

/-- Reverses dependency `d` without building links when in append-only mode (for order-independent
post-processing such as `topologicalNumbering` inside `routeEdges`). -/
@[inline] def reverseDependencyFast (g : SegmentGraph) (d : Nat) : SegmentGraph :=
  if !g.linksBuilt then
    let eWord := g.deps.endsWord d
    let sCode := upperField eWord
    let tCode := lowerField eWord
    setEndsWordIn g d (packPair tCode sCode)
  else g.reverseDependency d

/-- `HyperEdgeSegment.splitAt(splitPosition)` (Rust `HyperEdgeSegment::split_at`): segment `i` keeps its
incoming coordinates and gets the single outgoing coordinate `splitPosition`; the new split partner
(appended to the arena, index returned) gets `splitPosition` as incoming and the old outgoing
coordinates. All dependencies of segment `i` are removed (incoming first, then outgoing, in list
order of the copies taken before the removal). -/
def splitAt (g : SegmentGraph) (i : Nat) (splitPosition : Float) : SegmentGraph × Nat :=
  let g := g.ensureLinks
  let seg := g.segment i
  let partnerIdx := g.segments.size
  let partner : HyperEdgeSegment :=
    { routingDirection := seg.routingDirection
      splitPartner := some i
      outgoingConnectionCoordinates := seg.outgoingConnectionCoordinates
      incomingConnectionCoordinates := FloatArray.empty.push splitPosition }
  let incomingDeps := g.incomingDeps i
  let outgoingDeps := g.outgoingDeps i
  let g := g.pushSegment partner.recomputeExtent
  let g := g.modifySegment i fun s =>
    ({ s with splitPartner := some partnerIdx, outgoingConnectionCoordinates := FloatArray.empty.push splitPosition } : HyperEdgeSegment).recomputeExtent
  let g := incomingDeps.foldl (fun g d => g.removeDependency d) g
  let g := outgoingDeps.foldl (fun g d => g.removeDependency d) g
  (g, partnerIdx)

end SegmentGraph

end Elk.Alg.Layered.P5Edges.Orthogonal
