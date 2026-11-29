import Elk.Json.TransferOverlay
/-!
# Printing the document with the transfer overlay

`OverlayPrinter.render c model` is `(Overlay.materialize c model).render` (compact, keys in document
order) without building the rewritten document: the members the transfer writes are printed from
the overlay tables (numbers straight from the doubles, `appendElkNumber`), in the place
`Value.set` would put them (the first member of the key, or appended in the order of the writes),
and everything else is printed from the imported document. Element objects are found like
`Overlay.materialize` finds them (`ElemIndex`). Tested against `materialize` + `Printer.compact` in
`Tests.Json.Overlay`.
-/
namespace Elk.Json

namespace OverlayPrinter

open Printer Overlay

/-- Index in `Key.all` of the member name `k`, `29` for other names. -/
@[inline] def keyId (k : String) : Nat := (Key.idOfU k).toNat

/-! Indices in `Key.all` of the members the transfer writes or descends into (`USize`). -/
private def K_X : USize := 1
private def K_Y : USize := 2
private def K_WIDTH : USize := 3
private def K_HEIGHT : USize := 4
private def K_LABELS : USize := 5
private def K_PORTS : USize := 7
private def K_CHILDREN : USize := 10
private def K_EDGES : USize := 11
private def K_SECTIONS : USize := 18
private def K_START : USize := 19
private def K_END : USize := 20
private def K_BENDS : USize := 21
private def K_IN_SHAPE : USize := 22
private def K_OUT_SHAPE : USize := 23
private def K_IN_SECS : USize := 24
private def K_OUT_SECS : USize := 25
private def K_JUNCTION : USize := 26
private def K_CONTAINER : USize := 27
/-- A bit of `seen` past the member names: the replacement `sections` member was written. -/
private def BIT_SECTIONS_SET : UInt32 := (1 : UInt32) <<< 29

/-- The `seen` bit of member name index `j` (`0` for `KEY_NONE`). -/
@[inline] private def bitOf (j : USize) : UInt32 := if j < 29 then (1 : UInt32) <<< j.toUInt32 else 0

/-- Whether bit `j` is set in `seen`. -/
@[inline] private def has (seen : UInt32) (j : USize) : Bool := seen &&& bitOf j != 0

/-- `"k":` (`nonEmpty`: preceded by `,`) for the member name `k` with `USize` index `j`. -/
@[inline] private def memberKey (out : String) (nonEmpty : Bool) (k : String) (j : USize) : String :=
  if nonEmpty then
    if h : j < 29 then out ++ compactKeysNext.uget j (lt_compactKeysNext_size j h)
    else appendQuoted out ",\"" k "\":"
  else
    if h : j < 29 then out ++ compactKeysFirst.uget j (lt_compactKeysFirst_size j h)
    else appendQuoted out "\"" k "\":"

/-- The key literal of an ELK member name index `j` (`"key":` or `,"key":`). -/
@[inline] private def keyLit (nonEmpty : Bool) (j : USize) : String :=
  if h : j < 29 then
    if nonEmpty then compactKeysNext.uget j (lt_compactKeysNext_size j h)
    else compactKeysFirst.uget j (lt_compactKeysFirst_size j h)
  else ""

/-- The key of a member appended after the members of the object (`j` is a member name index). -/
@[inline] private def appendedKey (out : String) (nonEmpty : Bool) (j : USize) : String :=
  out ++ keyLit nonEmpty j

/-- A member of the document as `Printer.compactMembersU` prints it: an ELK member name with a plain
string value or a 1-element plain string array (`"sources":["n1"]`, `"targets":["n2"]`) in one
`append3`. -/
@[inline] private def plainMember (out : String) (nonEmpty : Bool) (k : String) (j : USize) (v : Value) : String :=
  match v with
  | .str s =>
    if hj : j < 29 then
      if !hasEscapes s (Utf8.usize s) rfl 0 then
        append3 out (if nonEmpty then compactKeysNextQ.uget j (lt_compactKeysNextQ_size j hj)
                     else compactKeysFirstQ.uget j (lt_compactKeysFirstQ_size j hj)) s "\""
      else escapeInto (memberKey out nonEmpty k j) s
    else escapeInto (memberKey out nonEmpty k j) s
  | .arr xs =>
    if hxs : xs.size == 1 then
      match xs[0]'(by simp at hxs; omega) with
      | .str s =>
        if hj : j < 29 then
          if !hasEscapes s (Utf8.usize s) rfl 0 then
            append3 out (if nonEmpty then compactKeysNextArrQ.uget j (lt_compactKeysNextArrQ_size j hj)
                         else compactKeysFirstArrQ.uget j (lt_compactKeysFirstArrQ_size j hj)) s "\"]"
          else compact false (.arr xs) (memberKey out nonEmpty k j)
        else compact false (.arr xs) (memberKey out nonEmpty k j)
      | _ => compact false (.arr xs) (memberKey out nonEmpty k j)
    else compact false (.arr xs) (memberKey out nonEmpty k j)
  | v => compact false v (memberKey out nonEmpty k j)

private theorem lt_size_of_lt_usize_fa (xs : FloatArray) (i : USize) (h : i < xs.size.toUSize) :
    i.toNat < xs.size := by
  have h1 : i.toNat < xs.size.toUSize.toNat := h
  have h2 : xs.size.toUSize.toNat ≤ xs.size := by
    simp
    exact Nat.mod_le _ _
  omega

/-- `pointsValue` from pair `i` on (`USize`-indexed `FloatArray.uget`). -/
private partial def pointItemsU (xs : FloatArray) (sz : USize) (hsz : sz = xs.size.toUSize)
    (i : USize) (out : String) : String :=
  let i1 := i + 1
  if h1 : i1 < sz then
    if h0 : i < sz then
      let x := xs.uget i (lt_size_of_lt_usize_fa xs i (hsz ▸ h0))
      let y := xs.uget i1 (lt_size_of_lt_usize_fa xs i1 (hsz ▸ h1))
      pointItemsU xs sz hsz (i + 2) (appendPoint out (if i != 0 then "," else "") x y)
    else out
  else out

/-- `pointsValue xs`. -/
@[inline] private def points (out : String) (xs : FloatArray) : String :=
  pointItemsU xs xs.size.toUSize rfl 0 (out ++ "[") ++ "]"

/-- `JsonId.toValue`. -/
@[inline] private def jsonId (out : String) : JsonId → String
  | .str s => escapeInto out s
  | .int i => pushNumber out (.int i)

/-- Appends `, "<key>": <jsonId>` in one `append3` for plain string ids (`preQ` is `,"<key>":"`,
`prePlain` is `,"<key>":`). -/
@[inline] private def appendJsonIdMember (out preQ prePlain : String) : JsonId → String
  | .str s =>
    if hasEscapes s (Utf8.usize s) rfl 0 then escapeInto (out ++ prePlain) s
    else append3 out preQ s "\""
  | .int i => pushNumber (out ++ prePlain) (.int i)

/-- An array of `JsonId.toValue`s from `i` on (`USize`-indexed). -/
private partial def jsonIdItemsU (ids : Array JsonId) (sz : USize) (hsz : sz = ids.usize)
    (i : USize) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    jsonIdItemsU ids sz hsz (i + 1)
      (jsonId out (ids.uget i (Value.lt_size_of_lt_usize_arr ids i (hsz ▸ h))))
  else out

/-! ## Sections -/

/-- Section member `j` written by the transfer (`j` is one it writes) with its key (`nonEmpty`: after
another member). -/
private def sectionMember (so : SectionOut) (j : USize) (nonEmpty : Bool) (out : String) : String :=
  if j == K_START then appendPoint out (keyLit nonEmpty j) so.sx so.sy
  else if j == K_END then appendPoint out (keyLit nonEmpty j) so.ex so.ey
  else
  let out := out ++ keyLit nonEmpty j
  if j == K_BENDS then points out so.bends
  else if j == K_IN_SHAPE then match so.inShape with
    | some id => jsonId out id
    | none => out
  else if j == K_OUT_SHAPE then match so.outShape with
    | some id => jsonId out id
    | none => out
  else if j == K_IN_SECS then match so.inSecs with
    | some ids => jsonIdItemsU ids ids.usize rfl 0 (out ++ "[") ++ "]"
    | none => out
  else match so.outSecs with
    | some ids => jsonIdItemsU ids ids.usize rfl 0 (out ++ "[") ++ "]"
    | none => out

/-- Whether the transfer writes member `j` of the section. -/
@[inline] private def sectionWrites (so : SectionOut) (j : USize) : Bool :=
  if j == K_START || j == K_END then true
  else if j == K_BENDS then so.bends.size != 0
  else if j == K_IN_SHAPE then so.inShape.isSome
  else if j == K_OUT_SHAPE then so.outShape.isSome
  else if j == K_IN_SECS then so.inSecs.isSome
  else if j == K_OUT_SECS then so.outSecs.isSome
  else false

/-- The written section members `j …` not in `seen`, appended in the order of the writes. -/
private partial def sectionAppends (so : SectionOut) (j : USize) (seen : UInt32) (nonEmpty : Bool)
    (out : String) : String :=
  if j <= K_OUT_SECS then
    if sectionWrites so j && !has seen j then
      sectionAppends so (j + 1) seen true (sectionMember so j nonEmpty out)
    else sectionAppends so (j + 1) seen nonEmpty out
  else out

/-- The members of a section's base object from `i` on (`USize`-indexed). -/
private partial def sectionMembersU (so : SectionOut) (kvs : Array (String × Value)) (sz : USize)
    (hsz : sz = kvs.usize) (i : USize) (seen : UInt32) (out : String) : String :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    let out := if j >= K_START && j <= K_OUT_SECS && !has seen j && sectionWrites so j then
        sectionMember so j (i != 0) out
      else plainMember out (i != 0) kv.1 j kv.2
    sectionMembersU so kvs sz hsz (i + 1) (seen ||| bitOf j) out
  else sectionAppends so K_START seen (sz != 0) out

/-- `sectionValue edgeId input so`. For the common fresh section (`so.base = none`), emits all fields
straight-line with compile-time key literals and zero recursion. -/
private def sectionObj (edgeId : String) (input : Option Value) (so : SectionOut) (out : String) : String :=
  match so.base with
  | some j =>
    let base : Array (String × Value) := match input with
      | some (.arr xs) =>
        match xs[j]? with
        | some (.obj kvs) => kvs
        | _ => #[]
      | _ => #[]
    sectionMembersU so base base.usize rfl 0 0 (out ++ "{") ++ "}"
  | none =>
    let out := match so.ident with
      | some s => plainMember (out ++ "{") false Key.id 0 (.str s)
      | none =>
        if hasEscapes edgeId (Utf8.usize edgeId) rfl 0 then
          plainMember (out ++ "{") false Key.id 0 (.str (so.fallbackId edgeId))
        else if so.index == 0 then
          append3 out "{\"id\":\"" edgeId "_s0\""
        else
          pushNat (append3 out "{\"id\":\"" edgeId "_s") so.index ++ "\""
    let out := appendPoint out ",\"startPoint\":" so.sx so.sy
    let out := appendPoint out ",\"endPoint\":" so.ex so.ey
    let out := if so.bends.size != 0 then points (out ++ ",\"bendPoints\":") so.bends else out
    let out := match so.inShape with
      | some id => appendJsonIdMember out ",\"incomingShape\":\"" ",\"incomingShape\":" id
      | none => out
    let out := match so.outShape with
      | some id => appendJsonIdMember out ",\"outgoingShape\":\"" ",\"outgoingShape\":" id
      | none => out
    let out := match so.inSecs with
      | some ids => jsonIdItemsU ids ids.usize rfl 0 (out ++ ",\"incomingSections\":[") ++ "]"
      | none => out
    let out := match so.outSecs with
      | some ids => jsonIdItemsU ids ids.usize rfl 0 (out ++ ",\"outgoingSections\":[") ++ "]"
      | none => out
    out ++ "}"

/-- The replacement `sections` array from section `i` on (`USize`-indexed). -/
private partial def sectionItemsU (edgeId : String) (input : Option Value) (secs : Array SectionOut)
    (sz : USize) (hsz : sz = secs.usize) (i : USize) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    sectionItemsU edgeId input secs sz hsz (i + 1)
      (sectionObj edgeId input (secs.uget i (Value.lt_size_of_lt_usize_arr secs i (hsz ▸ h))) out)
  else out

/-! ## Labels, ports, nodes and edges -/

/-- Member `x`/`y`/`width`/`height` (index `j`) of transferred shape `d` (dense index) with its key. -/
@[inline] private def xywh (ov : Overlay) (d : Nat) (j : USize) (nonEmpty : Bool) (out : String) : String :=
  let v := if j == K_X then ov.sx.get! d
    else if j == K_Y then ov.sy.get! d
    else if j == K_WIDTH then ov.sw.get! d
    else ov.sh.get! d
  appendPreElkNumber out (keyLit nonEmpty j) v

/-- `x`, `y`, `width`, `height` of shape `d` not in `seen`, appended in this order (fallback for empty objects). -/
private partial def xywhAppends (ov : Overlay) (d : Nat) (j : USize) (seen : UInt32) (nonEmpty : Bool)
    (out : String) : String :=
  if j <= K_HEIGHT then
    if !has seen j then xywhAppends ov d (j + 1) seen true (xywh ov d j nonEmpty out)
    else xywhAppends ov d (j + 1) seen nonEmpty out
  else out

/-- Straight-line `xywhAppends` for the universal non-empty shape object (`seen` bits 1..4). -/
@[inline] private def xywhAppendsFast (ov : Overlay) (d : Nat) (seen : UInt32) (nonEmpty : Bool)
    (out : String) : String :=
  if nonEmpty then
    let out := if seen &&& 0x2 == 0 then appendPreElkNumber out ",\"x\":" (ov.sx.get! d) else out
    let out := if seen &&& 0x4 == 0 then appendPreElkNumber out ",\"y\":" (ov.sy.get! d) else out
    let out := if seen &&& 0x8 == 0 then appendPreElkNumber out ",\"width\":" (ov.sw.get! d) else out
    if seen &&& 0x10 == 0 then appendPreElkNumber out ",\"height\":" (ov.sh.get! d) else out
  else xywhAppends ov d K_X seen false out

mutual

/-- A label object (label `l`). -/
partial def label (c : Ctx) (l : Nat) (kvs : Array (String × Value)) (out : String) : String :=
  let d := c.labelBase + l
  shapeMembers c 2 l d (c.ov.isDone d) kvs kvs.usize rfl 0 0 (out ++ "{") ++ "}"

/-- A port object (port `p`). -/
partial def port (c : Ctx) (p : Nat) (kvs : Array (String × Value)) (out : String) : String :=
  let d := c.portBase + p
  shapeMembers c 1 p d (c.ov.isDone d) kvs kvs.usize rfl 0 0 (out ++ "{") ++ "}"

/-- A node object (node `n`). -/
partial def node (c : Ctx) (n : Nat) (kvs : Array (String × Value)) (out : String) : String :=
  shapeMembers c 0 n n (c.ov.isDone n) kvs kvs.usize rfl 0 0 (out ++ "{") ++ "}"

/-- The members of a node (`kind` 0), port (1) or label (2) object from `i` on: element id `id`,
dense index `d`, pre-checked `done := c.ov.isDone d`. -/
partial def shapeMembers (c : Ctx) (kind : UInt8) (id d : Nat) (done : Bool)
    (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize) (i : USize)
    (seen : UInt32) (out : String) : String :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    let first := !has seen j
    let ne := i != 0
    let out :=
      if j <= K_HEIGHT && j >= K_X && first && done then xywh c.ov d j ne out
      else if first && j == K_LABELS && kind != 2 then
        match kv.2 with
        | .arr xs =>
          let firstLabel := if kind == 0 then c.ix.nodeFirstLabel.getD id 0 else c.ix.portFirstLabel.getD id 0
          labelItems c xs xs.usize rfl 0 firstLabel (memberKey out ne kv.1 j ++ "[") ++ "]"
        | v => plainMember out ne kv.1 j v
      else if first && kind == 0 && (j == K_PORTS || j == K_CHILDREN || j == K_EDGES) then
        match kv.2 with
        | .arr xs =>
          let out := memberKey out ne kv.1 j ++ "["
          let out :=
            if j == K_PORTS then portItems c xs xs.usize rfl 0 (c.ix.nodeFirstPort.getD id 0) out
            else if j == K_CHILDREN then childItems c xs xs.usize rfl 0 (id + 1) out
            else edgeItems c xs xs.usize rfl 0 (c.ix.nodeFirstEdge.getD id 0) out
          out ++ "]"
        | v => plainMember out ne kv.1 j v
      else plainMember out ne kv.1 j kv.2
    shapeMembers c kind id d done kvs sz hsz (i + 1) (seen ||| bitOf j) out
  else if done then xywhAppendsFast c.ov d seen (sz != 0) out
  else out

/-- The objects of a `labels` array from `i` on, the next one being label `l`. -/
partial def labelItems (c : Ctx) (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (l : Nat) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    match xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h)) with
    | .obj kvs => labelItems c xs sz hsz (i + 1) (l + 1) (label c l kvs out)
    | v => labelItems c xs sz hsz (i + 1) l (compact false v out)
  else out

/-- The objects of a `ports` array from `i` on, the next one being port `p`. -/
partial def portItems (c : Ctx) (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (p : Nat) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    match xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h)) with
    | .obj kvs => portItems c xs sz hsz (i + 1) (p + 1) (port c p kvs out)
    | v => portItems c xs sz hsz (i + 1) p (compact false v out)
  else out

/-- The objects of a `children` array from `i` on, the next one being node `n` (preorder ids). -/
partial def childItems (c : Ctx) (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (n : Nat) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    match xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h)) with
    | .obj kvs => childItems c xs sz hsz (i + 1) (c.ix.nodeSubtreeEnd.getD n (n + 1)) (node c n kvs out)
    | v => childItems c xs sz hsz (i + 1) n (compact false v out)
  else out

/-- The objects of an `edges` array from `i` on, the next one being edge `e`. -/
partial def edgeItems (c : Ctx) (xs : Array Value) (sz : USize) (hsz : sz = xs.usize)
    (i : USize) (e : Nat) (out : String) : String :=
  if h : i < sz then
    let out := if i != 0 then out ++ "," else out
    match xs.uget i (Value.lt_size_of_lt_usize_arr xs i (hsz ▸ h)) with
    | .obj kvs => edgeItems c xs sz hsz (i + 1) (e + 1) (edge c e kvs out)
    | v => edgeItems c xs sz hsz (i + 1) e (compact false v out)
  else out

/-- An edge object (edge `e`) with the writes of `transfer_layout_edge`. Skips looking up input
`sections` when no output section references a base section (`!eo.hasBase`). -/
partial def edge (c : Ctx) (e : Nat) (kvs : Array (String × Value)) (out : String) : String :=
  let eo? := c.ov.edges.getD e none
  let input := match eo? with
    | some eo => if eo.hasBase then Value.lookup kvs Key.sections else none
    | none => none
  edgeMembers c e eo? input kvs kvs.usize rfl 0 0 false (out ++ "{") ++ "}"

/-- The members of an edge object from `i` on (`nonEmpty`: a member was written; the first
`sections` member is dropped when the transfer replaces it). -/
partial def edgeMembers (c : Ctx) (e : Nat) (eo? : Option EdgeOut) (input : Option Value)
    (kvs : Array (String × Value)) (sz : USize) (hsz : sz = kvs.usize) (i : USize)
    (seen : UInt32) (nonEmpty : Bool) (out : String) : String :=
  if h : i < sz then
    let kv := kvs.uget i (Value.lt_size_of_lt_usize_arr kvs i (hsz ▸ h))
    let j := Key.idOfU kv.1
    let first := !has seen j
    let seen' := seen ||| bitOf j
    match eo? with
    | some eo =>
      if j == K_SECTIONS && !eo.sections.isEmpty then
        if first then edgeMembers c e eo? input kvs sz hsz (i + 1) seen' nonEmpty out
        else if seen &&& BIT_SECTIONS_SET == 0 then
          let out := sectionItemsU eo.edgeId input eo.sections eo.sections.usize rfl 0
            (memberKey out nonEmpty kv.1 j ++ "[") ++ "]"
          edgeMembers c e eo? input kvs sz hsz (i + 1) (seen' ||| BIT_SECTIONS_SET) true out
        else edgeMembers c e eo? input kvs sz hsz (i + 1) seen' true (plainMember out nonEmpty kv.1 j kv.2)
      else
        let out :=
          if first && j == K_JUNCTION && eo.junction.isSome then
            points (memberKey out nonEmpty kv.1 j) (eo.junction.getD .empty)
          else if first && j == K_CONTAINER && eo.container.isSome then
            plainMember out nonEmpty kv.1 j (.str (eo.container.getD ""))
          else edgeValue c e first nonEmpty kv.1 j kv.2 out
        edgeMembers c e eo? input kvs sz hsz (i + 1) seen' true out
    | none =>
      let out := edgeValue c e first nonEmpty kv.1 j kv.2 out
      edgeMembers c e eo? input kvs sz hsz (i + 1) seen' true out
  else
    match eo? with
    | some eo =>
      let replaced := !eo.sections.isEmpty && seen &&& BIT_SECTIONS_SET == 0
      let out := if replaced then
          sectionItemsU eo.edgeId input eo.sections eo.sections.usize rfl 0
            (appendedKey out nonEmpty K_SECTIONS ++ "[") ++ "]"
        else out
      let nonEmpty := nonEmpty || replaced
      let jp := eo.junction.isSome && !has seen K_JUNCTION
      let out := match eo.junction with
        | some xs => if jp then points (appendedKey out nonEmpty K_JUNCTION) xs else out
        | none => out
      let nonEmpty := nonEmpty || jp
      match eo.container with
      | some cid => if !has seen K_CONTAINER then plainMember out nonEmpty Key.container K_CONTAINER (.str cid) else out
      | none => out
    | none => out

/-- An edge member other than the transfer's writes, with its key: the edge labels, or the member
itself. -/
partial def edgeValue (c : Ctx) (e : Nat) (first nonEmpty : Bool) (k : String) (j : USize) (v : Value)
    (out : String) : String :=
  if first && j == K_LABELS then
    match v with
    | .arr xs => labelItems c xs xs.usize rfl 0 (c.ix.edgeFirstLabel.getD e 0) (memberKey out nonEmpty k j ++ "[") ++ "]"
    | v => plainMember out nonEmpty k j v
  else plainMember out nonEmpty k j v

end

/-- `(Overlay.materialize c model).render` (compact, document key order), printed into a buffer with
room for `cap` bytes. -/
def render (c : Ctx) (model : Value) (cap : Nat := 0) : String :=
  let out := stringWithCapacity cap.toUSize
  match model with
  | .obj kvs => node c 0 kvs out
  | v => compact false v out

end OverlayPrinter

end Elk.Json
