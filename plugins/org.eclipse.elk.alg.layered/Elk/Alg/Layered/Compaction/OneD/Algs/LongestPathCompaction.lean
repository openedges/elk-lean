import Elk.Alg.Common.Compaction.OneD.LongestPathCompaction
import Elk.Core.Util.Java
/-!
# `org.eclipse.elk.alg.layered.compaction.oned.algs.LongestPathCompaction`

The layered copy of the longest path compaction, used by the connected components compaction
(`OneDimensionalComponentsCompaction`). elk-rs has a single algorithm for both copies (ported as
`org.eclipse.elk.alg.common.compaction.oned.LongestPathCompaction`, the default of
`OneDimensionalCompactor`); this module follows the Java class:

* locks are the `reposition` flags of the layered `CNode` and `CGroup` (`Flags`), not an
  `ILockFunction`: a node of the processed group stays where it is (unless the group's start
  lies right of it) iff its group's `reposition` is `false`, and a constrained node raises its
  group's start to its own position iff its `reposition` is `false`. The caller maintains the
  flags as the layered `OneDimensionalCompactor` does (`applyLockingStrategy`, all node flags
  `true` again after every `compact()`, group flags kept until the next `applyLockingStrategy`);
* `Math.min`/`Math.max` propagate `NaN` (`javaMin`/`javaMax`), and the minimum start position is
  used as it is (elk-rs replaces a non-finite one by `0`). Groups left in a constraint cycle are
  never processed, so their nodes keep the start position `-∞`; the next mirroring and the group
  offsets turn that into `NaN`, as in Java.

The sink queue, the spacings, the delta bookkeeping and the final `applyPosition` are those of
the common version, whose pure helpers (`LongestPathCompaction.Pure`) this module reuses.
-/
namespace Elk.Alg.Layered.Compaction.OneD.Algs

open Elk.Core.Util Elk.Core.Options Elk.Alg.Common.Compaction.OneD

namespace LongestPathCompaction

open Elk.Alg.Common.Compaction.OneD.LongestPathCompaction.Pure
  (Env nodeAt groupAt spacing pendingContains setStartPos decOutDegree addDelta initGroups applyStarts)

/-- The `reposition` flags of one `compact()` run. -/
structure Flags where
  /-- `CNode.reposition` by node index (`true` out of range). -/
  node : Array Bool := #[]
  /-- `CGroup.reposition` by group index (`true` out of range). -/
  group : Array Bool := #[]
  deriving Inhabited

/-- `startPos := Math.max(startPos, x)`. -/
@[inline] def raiseStartPos (x : Float) (g : CGroup) : CGroup := { g with startPos := javaMax g.startPos x }

/-- The first node loop of the processed group `gi`: a node moves to its suggested position if
the group may be repositioned or the position lies right of the node, else it stays. -/
partial def startLoop (gi : Nat) (groupNodes : Array CNodeId) (reposition : Bool) (i : Nat)
    (nodes : Array CNode) (groups : Array CGroup) : Array CNode :=
  if h : i < groupNodes.size then
    let node := groupNodes[i]
    let n := nodeAt nodes node.idx
    let suggestedX := (groupAt groups gi).startPos + n.cGroupOffset.x
    let currentX := n.hitbox.x
    startLoop gi groupNodes reposition (i + 1)
      (nodes.modifyIn node.idx (setStartPos (if reposition || currentX < suggestedX then suggestedX else currentX)))
      groups
  else nodes

/-- The constraint loop of the processed group: for the node `groupNodes[i]`, its constraint `k`
on, then the following nodes. Pushes every group whose out degree drops to `0` and that is not
pending (`sinks[head:]`). -/
partial def edgeLoop (e : Env) (nodeReposition : Array Bool) (groupNodes : Array CNodeId) (head : Nat)
    (i k : Nat) (nodes : Array CNode) (groups : Array CGroup) (sinks : Array CGroupId) :
    Array CGroup × Array CGroupId :=
  if h : i < groupNodes.size then
    let node := groupNodes[i]
    let n := nodeAt nodes node.idx
    let cs := n.constraints
    if h2 : k < cs.size then
      let incNode := cs[k]
      let sp := spacing e nodes groups node incNode
      let inc := nodeAt nodes incNode.idx
      match inc.cGroup with
      | none => edgeLoop e nodeReposition groupNodes head i (k + 1) nodes groups sinks
      | some incGroup =>
        let incOffsetX := inc.cGroupOffset.x
        let groups := groups.modifyIn incGroup.idx (raiseStartPos (n.startPos + n.hitbox.width + sp - incOffsetX))
        let groups := if nodeReposition[incNode.idx]?.getD true then groups
          else groups.modifyIn incGroup.idx (raiseStartPos (inc.hitbox.x - incOffsetX))
        let groups := groups.modifyIn incGroup.idx decOutDegree
        let push := (groupAt groups incGroup.idx).outDegree == 0 && !pendingContains sinks incGroup head
        edgeLoop e nodeReposition groupNodes head i (k + 1) nodes groups (if push then sinks.push incGroup else sinks)
    else edgeLoop e nodeReposition groupNodes head (i + 1) 0 nodes groups sinks
  else (groups, sinks)

/-- Processes the sink queue from `head` on (body of Java's `while (!sinks.isEmpty())`). -/
partial def drain (e : Env) (flags : Flags) (nodes : Array CNode) (groups : Array CGroup)
    (sinks : Array CGroupId) (head : Nat) : Array CNode × Array CGroup :=
  if h : head < sinks.size then
    let gi := sinks[head].idx
    let grp := groupAt groups gi
    match grp.reference with
    | none => drain e flags nodes groups sinks (head + 1)
    | some reference =>
      let groupNodes := grp.cNodes
      let referenceX := (nodeAt nodes reference.idx).hitbox.x
      let nodes := startLoop gi groupNodes (flags.group[gi]?.getD true) 0 nodes groups
      let diff := referenceX - (nodeAt nodes reference.idx).startPos
      let groups := groups.modifyIn gi (addDelta e.right diff)
      let (groups, sinks) := edgeLoop e flags.node groupNodes (head + 1) 0 0 nodes groups sinks
      drain e flags nodes groups sinks (head + 1)
  else (nodes, groups)

/-- `Math.min` over the nodes `nodes[i:]` with a group that has a reference of the reference's x
plus the node's group offset. -/
partial def minStart (nodes : Array CNode) (groups : Array CGroup) (i : Nat) (acc : Float) : Float :=
  if h : i < nodes.size then
    let n := nodes[i]
    match n.cGroup with
    | none => minStart nodes groups (i + 1) acc
    | some nodeGroup =>
      match (groupAt groups nodeGroup.idx).reference with
      | none => minStart nodes groups (i + 1) acc
      | some reference =>
        minStart nodes groups (i + 1) (javaMin acc ((nodeAt nodes reference.idx).hitbox.x + n.cGroupOffset.x))
  else acc

/-- Java `compact(compactor)` on the graph with the given flags, spacings handler and direction. -/
def compactGraph (flags : Flags) (sh : SpacingsHandler) (dir : Direction) (g : CGraph) : CGraph :=
  match g with
  | ⟨nodes, groups, sd, ph, pv⟩ =>
    let (groups, sinks) := initGroups (minStart nodes groups 0 Float.posInf) 0 groups #[]
    let e : Env := { lockFun := none, sh, dir, horizontal := dir.isHorizontal, right := dir == .right || dir == .down,
                     supportedDirections := sd, predefinedHorizontal := ph, predefinedVertical := pv }
    let (nodes, groups) := drain e flags nodes groups sinks 0
    ⟨applyStarts 0 nodes, groups, sd, ph, pv⟩

/-- `LongestPathCompaction.compact(compactor)` with the `reposition` flags `flags`. -/
def compact (flags : Flags) : CompactM Unit := do
  let s ← get
  let sh := s.spacingsHandler
  let dir := s.direction
  let g ← modifyGet fun s => (s.cGraph, { s with cGraph := {} })
  let g := compactGraph flags sh dir g
  modify fun s => { s with cGraph := g }

end LongestPathCompaction

/-- `new LongestPathCompaction()` of `org.eclipse.elk.alg.layered.compaction.oned.algs`, run with
the `reposition` flags `flags` (see the module doc). -/
def LongestPathCompaction (flags : LongestPathCompaction.Flags) : CompactionAlgorithm :=
  ⟨LongestPathCompaction.compact flags⟩

end Elk.Alg.Layered.Compaction.OneD.Algs
