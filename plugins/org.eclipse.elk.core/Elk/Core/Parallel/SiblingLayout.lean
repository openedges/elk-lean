import Elk.Core.Parallel.SubtreeFork
import Elk.Core.Util.ProgressMonitor
/-!
# Parallel sibling layout (elk-lean addition, agent PAR)

`RecursiveGraphLayoutEngine.layoutRecursively` lays out the children of a node one after another
(`for child in children: layoutRecursively child; applyConfiguredNodeScaling child`), like ELK Java.
`layoutSiblings?` runs that loop on Lean `Task`s when the result cannot depend on the order and
returns `none` otherwise (the caller then runs its own sequential loop, unchanged):

1. *Cheap rejections*: fewer than two children with children, a non-null progress monitor (its
   sub-monitors and logs are ordered), thread cap ≤ 1, no free helper slot, no task manager, a
   sequential guard (trace recorder, debug output), fewer than two sub-trees of at least
   `Settings.minWork` elements.
2. *Units and segments*: every child is a unit. `computeOwnership` gives the domains and the
   eligibility test; a unit that fails it (a hierarchy-crossing edge leaves its sub-tree) is a
   barrier: it runs alone, in order, on the merged arena. The runs of eligible units between barriers
   are the segments. A segment with at least two heavy units is split into contiguous chunks of about
   equal work, one per helper slot taken plus one for the calling thread.
3. *Fork*: every chunk gets the arena value as it is before the segment and runs its units in order
   (`runChunk`); the calling thread runs the first chunk itself.
4. *Join in order*: chunk by chunk, `checkChunk`/`mergeChunk` verify that the chunk changed nothing
   outside its domains and copy its domains into the merged arena (created elements renumbered).
   The first unit that threw — in sibling order — ends the loop with its exception, exactly as the
   sequential loop does: earlier chunks have been merged and checked, the failing chunk's arena (its
   units up to the one that threw, as far as that one got) is checked and merged too, so the arena
   left behind is the sequential one; later chunks are cancelled and not waited for (they may not
   even terminate; in the sequential run they would never have started). A write outside the domains
   makes the whole segment run sequentially on the original arena (`fallback`), which also reproduces
   the exception and its arena exactly.

Determinism argument and audit: `docs/parallel-layout.md`.
-/
namespace Elk.Core.Parallel

open Elk.Graph Elk.Core.Util

/-- What a chunk reports: the units' results (in order), the first exception (index within the
chunk) and the arena after its units. -/
structure ChunkOutcome (α : Type) where
  results : Array α
  failure : Option (Nat × IO.Error)
  graph : ElkGraph

/-- Runs `units[i:]` in order; stops at the first exception. -/
private partial def runUnits {α : Type} (unit : NodeId → ElkM α) (units : Array NodeId) (i : Nat)
    (acc : Array α) : ElkM (Array α × Option (Nat × IO.Error)) := do
  if h : i < units.size then
    match ← (try (.ok <$> unit units[i]) catch e => pure (.error e) : ElkM (Except IO.Error α)) with
    | .ok r => runUnits unit units (i + 1) (acc.push r)
    | .error e => return (acc, some (i, e))
  else return (acc, none)

/-- Runs the units of one chunk in order on the arena `g`. -/
def runChunk {α : Type} (unit : NodeId → ElkM α) (units : Array NodeId) (g : ElkGraph) : IO (ChunkOutcome α) := do
  let ((results, failure), graph) ← (runUnits unit units 0 (Array.mkEmpty units.size)).run g
  return { results, failure, graph }

/-- Splits `work` (per unit, in order) into `parts` contiguous ranges of about equal sum; returns
the start index of every range (the first is `0`); never an empty range. -/
def balancedCuts (work : Array Nat) (parts : Nat) : Array Nat := Id.run do
  let total := work.foldl (· + ·) 0
  let parts := max 1 (min parts work.size)
  let mut cuts : Array Nat := #[0]
  let mut acc := 0
  for h : i in [0:work.size] do
    -- a cut before unit `i` once the prefix reaches the next share, keeping one unit per later range
    if i > 0 && cuts.size < parts && acc * parts ≥ total * cuts.size && work.size - i ≥ parts - cuts.size then
      cuts := cuts.push i
    acc := acc + work[i]
  -- ranges still missing (all work at the end): cut the tail one unit per range
  while cuts.size < parts do
    cuts := cuts.push (work.size - (parts - cuts.size))
  return cuts

/-- Min-max contiguous partition (painter's partition) on linear `work`: returns `parts` non-empty
contiguous range starts minimising the heaviest chunk sum. Strictly improves critical-path balance
over prefix-threshold `balancedCuts` on skewed segments (e.g. isolating a dominant mid-segment unit
or pairing a tiny unit with an adjacent neighbour on `Trilateration` and `PrintingPress`). -/
def minMaxCuts (work : Array Nat) (parts : Nat) : Array Nat := Id.run do
  let n := work.size
  let parts := max 1 (min parts n)
  if parts == 1 then return #[0]
  if parts == n then return Array.range n
  let mut lo : Nat := 0
  let mut hi : Nat := 0
  for x in work do
    if x > lo then lo := x
    hi := hi + x
  -- binary search for the smallest max-chunk sum `cap` achievable in `≤ parts` chunks
  while lo < hi do
    let mid := lo + (hi - lo) / 2
    let mut used := 1
    let mut cur := 0
    for x in work do
      if cur + x > mid then
        used := used + 1
        cur := x
      else
        cur := cur + x
    if used ≤ parts then hi := mid else lo := mid + 1
  -- build `parts` non-empty cuts with cap `lo`, reserving at least one unit for each remaining range
  let cap := lo
  let mut cuts : Array Nat := Array.mkEmpty parts
  cuts := cuts.push 0
  let mut cur := work[0]!
  for h : i in [1:work.size] do
    let x := work[i]
    let remParts := parts - cuts.size
    if remParts > 0 && (cur + x > cap || work.size - i == remParts) then
      cuts := cuts.push i
      cur := x
    else
      cur := cur + x
  return cuts

/-- How a segment ended. -/
private inductive SegmentEnd (α : Type) where
  | merged (graph : ElkGraph) (results : Array α)
  /-- A unit threw; `failedUnit` is its 0-based index within the segment and `graph` is the arena
  the sequential loop would leave behind. -/
  | failed (failedUnit : Nat) (error : IO.Error) (graph : ElkGraph)
  | fallback

/-- Waits for the chunk tasks in order, checks and merges them (see the module doc). -/
private def joinChunks {α : Type} (orig : ElkGraph) (own : Ownership) (unitBase : Nat)
    (cuts : Array Nat) (segLen : Nat) (first : ChunkOutcome α)
    (tasks : Array (Task (Except IO.Error (ChunkOutcome α))))
    (remapResult : Remap → α → α) : IO (SegmentEnd α) := do
  let cancelFrom (k : Nat) : IO Unit := do
    for h : j in [k:tasks.size] do IO.cancel tasks[j]
  let lo0 := cuts[0]?.getD 0
  let hi0 := cuts[1]?.getD segLen
  if !checkChunkRange orig first.graph own (unitBase + lo0) (unitBase + hi0) then
    cancelFrom 0
    return .fallback
  if let some (localIdx, e) := first.failure then
    cancelFrom 0
    return .failed (lo0 + localIdx) e first.graph
  let mut merged := first.graph
  let mut results := first.results
  for h : t in [0:tasks.size] do
    let outcome ← match ← IO.wait tasks[t] with
      | .ok o => pure o
      | .error _ => cancelFrom (t + 1); return .fallback
    let lo := cuts[t + 1]?.getD segLen
    let hi := cuts[t + 2]?.getD segLen
    match mergeChunkRange orig outcome.graph merged own (unitBase + lo) (unitBase + hi) with
    | some (m, r) =>
      if let some (localIdx, e) := outcome.failure then
        cancelFrom (t + 1)
        return .failed (lo + localIdx) e m
      merged := m
      results := results ++ (if r.isId then outcome.results else outcome.results.map (remapResult r))
    | none =>
      cancelFrom (t + 1)
      return .fallback
  return .merged merged results

/-- Forks the chunks of one segment and joins them, returning the raw `SegmentEnd` (with
`failedUnit` translated to the global unit index `unitBase + failedUnit`). -/
private def runSegmentParallelRaw {α : Type} (unit : NodeId → ElkM α) (remapResult : Remap → α → α)
    (units : Array NodeId) (unitBase : Nat) (cuts : Array Nat) (own : Ownership) :
    ElkM (SegmentEnd α) := do
  let orig ← get
  let chunk (c : Nat) : Array NodeId :=
    units.extract (cuts[c]?.getD units.size) (cuts[c + 1]?.getD units.size)
  let mut tasks : Array (Task (Except IO.Error (ChunkOutcome α))) := #[]
  for c in [1:cuts.size] do
    let us := chunk c
    tasks := tasks.push (← IO.asTask (do try runChunk unit us orig finally releaseHelper))
  let first ← runChunk unit (chunk 0) orig
  match ← joinChunks orig own unitBase cuts units.size first tasks remapResult with
  | .merged g results => return .merged g results
  | .failed u e g => return .failed (unitBase + u) e g
  | .fallback => return .fallback

/-- Forks the chunks of one segment, joins them and installs the merged arena. `units` are the
segment's units (global unit indices `unitBase + i`), `cuts` the chunk starts. -/
private def runSegmentParallel {α : Type} (unit : NodeId → ElkM α) (remapResult : Remap → α → α)
    (units : Array NodeId) (unitBase : Nat) (cuts : Array Nat) (own : Ownership) :
    ElkM (Option (Array α)) := do
  match ← runSegmentParallelRaw unit remapResult units unitBase cuts own with
  | .merged g results =>
    bumpStats fun s => { s with parallelSegments := s.parallelSegments + 1, chunks := s.chunks + cuts.size }
    set g
    return some results
  | .failed _ e g =>
    bumpStats fun s => { s with failures := s.failures + 1 }
    set g
    throw e
  | .fallback =>
    bumpStats fun s => { s with fallbacks := s.fallbacks + 1 }
    return none

/-- Runs units in order on the current arena (barriers, light segments, fallbacks). -/
private def runSequential {α : Type} (unit : NodeId → ElkM α) (units : Array NodeId) : ElkM (Array α) := do
  let mut out : Array α := Array.mkEmpty units.size
  for u in units do out := out.push (← unit u)
  return out

/-- Whether any contiguous closed segment of `units` has at least two heavy units; also returns the
end index (exclusive) of the last such segment. -/
private def hasParallelSegment (closed : Array Bool) (work : Array Nat) (minW : Nat) : Bool × Nat := Id.run do
  let threshold := max minW 1
  let mut found := false
  let mut lastEnd := 0
  let mut i := 0
  while i < closed.size do
    if !closed[i]! then
      i := i + 1
    else
      let mut j := i
      let mut segHeavy := 0
      while j < closed.size && closed[j]! do
        if (work[j]?.getD 0) ≥ threshold then segHeavy := segHeavy + 1
        j := j + 1
      if segHeavy ≥ 2 then
        found := true
        lastEnd := j
      i := j
  return (found, lastEnd)

/-- The parallel sibling loop (see the module doc). `unit child` must be the loop body for one child
(lay it out, scale it) and `remapResult` renumber created elements referenced by a unit result.
Returns `none` when the loop should run sequentially (nothing has been changed then). -/
def layoutSiblings? {α : Type} (children : Array NodeId) (monitor : ProgressMonitor)
    (unit : NodeId → ElkM α) (remapResult : Remap → α → α) : ElkM (Option (Array α)) := do
  if children.size < 2 || monitor.state.isSome then return none
  if (← threads) ≤ 1 then return none
  let compound := (← get).nodes
  let nCompound : Nat := children.foldl (init := 0) fun n c =>
    if ((compound[c.idx]?).map (!·.children.isEmpty)).getD false then n + 1 else n
  if nCompound < 2 then return none
  if (← freeHelpers) == 0 then return none
  if ← sequentialForced then return none
  if !(← taskManagerAvailable) then return none
  let minW ← minWork
  let g ← get
  let work := children.map (subtreeWork g ·)
  let heavy (w : Nat) : Bool := w ≥ max minW 1
  if (work.filter heavy).size < 2 then return none
  let own := computeOwnership g children
  -- no contiguous closed segment with at least two heavy units: the plain loop (nothing to win)
  if !(hasParallelSegment own.closed work minW).1 then return none
  -- segments: maximal runs of eligible units; barriers in between
  let mut out : Array α := Array.mkEmpty children.size
  let mut i := 0
  while i < children.size do
    if !(own.closed[i]?.getD false) then
      out := out.push (← unit children[i]!)
      i := i + 1
      continue
    let mut j := i
    while j < children.size && (own.closed[j]?.getD false) do j := j + 1
    let segUnits := children.extract i j
    let segWork := work.extract i j
    let nHeavy := (segWork.filter heavy).size
    let mut done := false
    if nHeavy ≥ 2 then
      let helpers ← acquireHelpers (nHeavy - 1)
      if helpers > 0 then
        -- the owner tables of the arena as it is now (barriers or earlier segments may have
        -- changed it); the segment stays eligible
        let cur ← get
        let own' := if i == 0 then own else computeOwnership cur children
        if (own'.closed.extract i j).all id && own'.closed.size ≥ j then
          let cuts := minMaxCuts segWork (helpers + 1)
          -- give back the slots the cuts do not use
          for _ in [cuts.size:helpers + 1] do releaseHelper
          match ← runSegmentParallel unit remapResult segUnits i cuts own' with
          | some rs => out := out ++ rs; done := true
          | none => pure ()
        else
          for _ in [0:helpers] do releaseHelper
    if !done then out := out ++ (← runSequential unit segUnits)
    i := j
  return some out

/-! ## Parallel `INCLUDE_CHILDREN` BFS -/

/-- Plan discovered by the read-only BFS of `INCLUDE_CHILDREN` in
`RecursiveGraphLayoutEngine.layoutRecursively`. -/
structure IncludeChildrenPlan where
  /-- Non-stop nodes whose `HIERARCHY_HANDLING` is currently `.inherit` (or unset), in BFS order. -/
  pNodes : Array NodeId
  /-- Separate units (`stopHierarchy || algorithmSwitch`), in BFS order. -/
  units : Array NodeId
  /-- For each unit `k`, how many `pNodes` were visited strictly before `units[k]` in BFS order. -/
  unitPPrefix : Array Nat
  /-- Number of separate units that have children. -/
  compoundUnits : Nat
  deriving Inhabited

/-- Pure read-only BFS over an `INCLUDE_CHILDREN` node `layoutNode` (with resolved algorithm id
`algId`). Returns `none` if the graph structure is malformed (missing/mismatched `parent`, cycle, or
duplicate child) or has fewer than two compound separate units, leaving the caller to run its
sequential BFS unchanged. -/
def discoverIncludeChildrenUnits (g : ElkGraph) (layoutNode : NodeId) (algId : String) :
    Option IncludeChildrenPlan := Id.run do
  let some layoutNd := g.nodes[layoutNode.idx]? | return none
  let layoutHandling := layoutNd.props.getD Elk.Core.Options.CoreOptions.HIERARCHY_HANDLING .separateChildren
  if layoutHandling != .includeChildren then return none
  let children := layoutNd.children
  if children.isEmpty then return none
  let maxNodes := g.nodes.size
  if children.size ≥ maxNodes then return none
  let mut qNode : Array NodeId := Array.mkEmpty children.size
  let mut qParent : Array NodeId := Array.mkEmpty children.size
  for c in children do
    qNode := qNode.push c
    qParent := qParent.push layoutNode
  let mut pNodes : Array NodeId := #[]
  let mut units : Array NodeId := #[]
  let mut unitPPrefix : Array Nat := #[]
  let mut compoundUnits := 0
  let mut head := 0
  while h : head < qNode.size do
    let n := qNode[head]
    let bfsParent := qParent[head]!
    head := head + 1
    if n == layoutNode then return none
    let some nd := g.nodes[n.idx]? | return none
    if nd.parent != some bfsParent then return none
    let rawHandling := nd.props.getD Elk.Core.Options.CoreOptions.HIERARCHY_HANDLING .inherit
    let effHandling := if rawHandling == .inherit then layoutHandling else rawHandling
    let stopHierarchy := effHandling == .separateChildren
    let algorithmSwitch := nd.props.has Elk.Core.Options.CoreOptions.ALGORITHM &&
      nd.props.get Elk.Core.Options.CoreOptions.RESOLVED_ALGORITHM != some algId
    if stopHierarchy || algorithmSwitch then
      units := units.push n
      unitPPrefix := unitPPrefix.push pNodes.size
      if !nd.children.isEmpty then compoundUnits := compoundUnits + 1
    else
      if rawHandling == .inherit then pNodes := pNodes.push n
      if !nd.children.isEmpty then
        if qNode.size + nd.children.size ≥ maxNodes then return none
        for gc in nd.children do
          qNode := qNode.push gc
          qParent := qParent.push n
  if units.size < 2 || compoundUnits < 2 then return none
  -- verify no node was visited twice (e.g. duplicate entries in a node's `children` array)
  let mut seen : Array Bool := Array.replicate maxNodes false
  for n in qNode do
    if h : n.idx < seen.size then
      if seen[n.idx] then return none
      seen := seen.set n.idx true
    else return none
  return some { pNodes, units, unitPPrefix, compoundUnits }

/-- Restores the `props` of `pNodes[fromIdx .. pEnd)` from `saved` (which holds `pNodes[pStart .. pEnd)`). -/
private def restorePProps (g : ElkGraph) (pNodes : Array NodeId) (pStart fromIdx pEnd : Nat)
    (saved : Array PropertyMap) : ElkGraph := Id.run do
  let mut g := g
  for m in [fromIdx:pEnd] do
    if let some props := saved[m - pStart]? then
      if let some p := pNodes[m]? then
        g := g.modifyNode p fun nd => { nd with props := props }
  return g

/-- Cheap pre-filter for `layoutIncludeChildren?`: whether the `INCLUDE_CHILDREN` sub-tree rooted
at `layoutNode` contains at least two compound separate units (`!children.isEmpty` and
`stopHierarchy || algorithmSwitch`). Visits only compound nodes, skipping leaves and avoiding
`freeHelpers`/`sequentialForced`/`taskManagerAvailable` when no parallelisable units exist. -/
private def hasTwoCompoundSeparateUnits (g : ElkGraph) (layoutNode : NodeId) (algId : String) : Bool := Id.run do
  let some layoutNd := g.nodes[layoutNode.idx]? | return false
  let children := layoutNd.children
  if children.isEmpty then return false
  let maxSteps := g.nodes.size
  let mut stack : Array NodeId := #[]
  for c in children do
    if let some cnd := g.nodes[c.idx]? then
      if !cnd.children.isEmpty then stack := stack.push c
  let mut found := 0
  let mut steps := 0
  while !stack.isEmpty && steps < maxSteps do
    let n := stack.back!
    stack := stack.pop
    steps := steps + 1
    if let some nd := g.nodes[n.idx]? then
      let separate :=
        if nd.props.entries.isEmpty then false
        else
          let stopH := nd.props.getD Elk.Core.Options.CoreOptions.HIERARCHY_HANDLING .inherit == .separateChildren
          let algSw := nd.props.has Elk.Core.Options.CoreOptions.ALGORITHM &&
            nd.props.get Elk.Core.Options.CoreOptions.RESOLVED_ALGORITHM != some algId
          stopH || algSw
      if separate then
        found := found + 1
        if found ≥ 2 then return true
      else
        for gc in nd.children do
          if let some gnd := g.nodes[gc.idx]? then
            if !gnd.children.isEmpty then stack := stack.push gc
  return false

/-- Parallel execution of the separate units (`stopHierarchy || algorithmSwitch`) discovered inside
an `INCLUDE_CHILDREN` node's BFS in `RecursiveGraphLayoutEngine.layoutRecursively`.

Determinism invariants:
* Every separate unit stops BFS expansion, so unit sub-trees are pairwise disjoint and disjoint from
  all non-stop (`pNodes`) and ancestor nodes.
* Non-stop `pNodes` receive `inheritNode` lazily per segment up to the last unit in the segment;
  every strict ancestor of a unit precedes it in BFS order, so every unit sees the exact ancestor
  `HIERARCHY_HANDLING` state of the sequential BFS, while audited providers never read non-ancestor
  `pNodes`' `HIERARCHY_HANDLING`.
* `checkChunkRange`/`mergeChunkRange` guarantee at runtime that no chunk writes outside its domain
  (including any `pNode`, ancestor, or other unit). On a domain violation (`fallback`), `pNodes` for
  the segment are restored to their exact pre-segment `PropertyMap`s and the segment runs
  sequentially in exact BFS order.
* On an exception from unit `f`, chunks are joined in BFS order, `pNodes` visited after `f` in BFS
  order have their original `PropertyMap`s restored, and `f`'s exact exception and arena are left
  behind.
* Returns `none` (zero arena mutations) when sequential, monitored, guarded, malformed, containing
  an unknown-algorithm barrier before a parallel segment, or lacking a parallelisable segment. -/
def layoutIncludeChildren? {α : Type} (layoutNode : NodeId) (algId : String) (monitor : ProgressMonitor)
    (inheritNode : NodeId → ElkM Unit) (unit : NodeId → ElkM α) (remapResult : Remap → α → α) :
    ElkM (Option (Array α)) := do
  if monitor.state.isSome then return none
  if (← threads) ≤ 1 then return none
  if !hasTwoCompoundSeparateUnits (← get) layoutNode algId then return none
  if (← freeHelpers) == 0 then return none
  if ← sequentialForced then return none
  if !(← taskManagerAvailable) then return none
  let g ← get
  let some plan := discoverIncludeChildrenUnits g layoutNode algId | return none
  let minW ← minWork
  let work := plan.units.map (subtreeWork g ·)
  let heavy (w : Nat) : Bool := w ≥ max minW 1
  if (work.filter heavy).size < 2 then return none
  let own := computeOwnership g plan.units
  let (hasPar, lastParEnd) := hasParallelSegment own.closed work minW
  if !hasPar then return none
  -- an unknown-algorithm barrier before a parallel segment could in principle mutate later BFS
  -- nodes' `children` or hierarchy options; stay on the sequential BFS in that case
  for k in [0:lastParEnd] do
    if own.unknownAlg[k]?.getD false then return none
  let mut out : Array α := Array.mkEmpty plan.units.size
  let mut appliedP := 0
  let advanceP (target : Nat) (cur : Nat) : ElkM Nat := do
    let mut idx := cur
    while idx < target do
      inheritNode plan.pNodes[idx]!
      idx := idx + 1
    return idx
  let mut i := 0
  while i < plan.units.size do
    if !(own.closed[i]?.getD false) then
      appliedP ← advanceP (plan.unitPPrefix[i]?.getD appliedP) appliedP
      out := out.push (← unit plan.units[i]!)
      i := i + 1
      continue
    let mut j := i
    while j < plan.units.size && (own.closed[j]?.getD false) do j := j + 1
    let segUnits := plan.units.extract i j
    let segWork := work.extract i j
    let nHeavy := (segWork.filter heavy).size
    let mut done := false
    if nHeavy ≥ 2 then
      let helpers ← acquireHelpers (nHeavy - 1)
      if helpers > 0 then
        let cur ← get
        let own' := if i == 0 then own else computeOwnership cur plan.units
        if (own'.closed.extract i j).all id && own'.closed.size ≥ j then
          let cuts := minMaxCuts segWork (helpers + 1)
          for _ in [cuts.size:helpers + 1] do releaseHelper
          let pStart := appliedP
          let pEnd := plan.unitPPrefix[j - 1]?.getD pStart
          let mut savedPProps : Array PropertyMap := Array.mkEmpty (pEnd - pStart)
          for m in [pStart:pEnd] do
            savedPProps := savedPProps.push (← ElkM.getNode plan.pNodes[m]!).props
          appliedP ← advanceP pEnd appliedP
          match ← runSegmentParallelRaw unit remapResult segUnits i cuts own' with
          | .merged g' rs =>
            bumpStats fun s => { s with parallelSegments := s.parallelSegments + 1, chunks := s.chunks + cuts.size }
            set g'
            out := out ++ rs
            done := true
          | .failed failedGlobal e g' =>
            bumpStats fun s => { s with failures := s.failures + 1 }
            let failP := plan.unitPPrefix[failedGlobal]?.getD pStart
            set (restorePProps g' plan.pNodes pStart failP pEnd savedPProps)
            throw e
          | .fallback =>
            bumpStats fun s => { s with fallbacks := s.fallbacks + 1 }
            modify fun curG => restorePProps curG plan.pNodes pStart pStart pEnd savedPProps
            appliedP := pStart
        else
          for _ in [0:helpers] do releaseHelper
    if !done then
      for k in [i:j] do
        appliedP ← advanceP (plan.unitPPrefix[k]?.getD appliedP) appliedP
        out := out.push (← unit plan.units[k]!)
    i := j
  let _ ← advanceP plan.pNodes.size appliedP
  return some out

end Elk.Core.Parallel
