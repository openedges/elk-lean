import Tests.Framework
import Elk.Api
/-!
Tests for parallel `INCLUDE_CHILDREN` BFS layout (`Elk.Core.Parallel.layoutIncludeChildren?`,
`Elk.Core.Parallel.discoverIncludeChildrenUnits`, OPT-PAR, `docs/parallel-layout.md`).

* `core.parallel.includeChildren.plan`: BFS discovery order (`pNodes`, `units`, `unitPPrefix`,
  `compoundUnits`) and rejection on malformed/small graphs.
* `core.parallel.includeChildren.differential`: multi-depth `SEPARATE_CHILDREN` and `algorithmSwitch`
  units, nested `INCLUDE_CHILDREN`, scaling, `NO_LAYOUT`, barriers and 40 random `INCLUDE_CHILDREN`
  hierarchies compared byte-for-byte between thread cap 1 and 4 at `minWork = 0`.
* `core.parallel.includeChildren.insideSelfLoops`: inside self loops on depth-1 and depth-2
  separate units plus a pass-through `pNode`.
* `core.parallel.includeChildren.failures`: throwing separate units in every single position and
  pair (22 patterns) with interleaved unset `pNodes`, verifying identical exception order and
  identical post-exception arena (including `HIERARCHY_HANDLING` on every `pNode`).
* `core.parallel.includeChildren.fallback`: domain-violation fallback (restoring `pNodes` before
  sequential re-execution, both on success and exception) and unknown-algorithm barrier safety.
-/
namespace Tests.Core.ParallelIncludeChildren

open Tests Elk Elk.Graph Elk.Api Elk.Json Elk.Core Elk.Core.Options Elk.Core.Data Elk.Core.Parallel

private def layoutWith (threads minW : Nat) (json : String) : IO (Except String String) := do
  let previous ← minWorkRef.get
  minWorkRef.set minW
  try withThreads threads (layoutJson json "" (sortKeys := true)) finally minWorkRef.set previous

private def importResolved (json : String) : IO (NodeId × ElkGraph) := do
  let .ok v := Elk.Json.parse json | throw (IO.userError "not JSON")
  ensureInitialized
  let defaults ← match ← GlobalOptions.parse "{}" with
    | .ok g => pure g
    | .error e => throw (IO.userError e)
  let ((root, _), g) ← (ImportM.run (JsonImporter.transform v) { defaults := some defaults }).run {}
  let ((), g) ← (do
      let resolver ← LayoutAlgorithmResolver.new
      Elk.Core.Util.ElkUtil.applyVisitors root #[resolver.toVisitor] : ElkM Unit).run g
  return (root, g)

private def nodeById (g : ElkGraph) (id : String) : NodeId :=
  ⟨(g.nodes.findIdx? (·.identifier == some id)).getD 0⟩

private def showResult : Except String String → String
  | .ok s => s
  | .error e => s!"error: {e}"

/-- Captures the full post-engine arena state: error (or `"no error"`), every node's geometry and
`HIERARCHY_HANDLING` property, every edge's sections and total section count. -/
private def engineFullState (threads minW : Nat) (json : String) : IO String := do
  let (root, g) ← importResolved json
  let previous ← minWorkRef.get
  minWorkRef.set minW
  let (err, g) ← (try withThreads threads (((do
        try
          RecursiveGraphLayoutEngine.layout root Elk.Core.Util.ProgressMonitor.null
          pure "no error"
        catch e => pure (toString e)) : ElkM String).run g)
    finally minWorkRef.set previous)
  let nodes := g.nodes.map fun n =>
    let hh := match n.props.get CoreOptions.HIERARCHY_HANDLING with
      | some h => toString (repr h)
      | none => "none"
    s!"{n.identifier}:{n.x},{n.y},{n.width},{n.height}|hh={hh}"
  let edges := g.edges.map fun e => s!"{e.identifier}:{(e.sections.map fun sid =>
    let sec := g.edgeSection sid
    s!"{sec.startX},{sec.startY},{sec.endX},{sec.endY},{sec.bendPoints.size}").toList}"
  return s!"{err}\n{nodes.toList}\n{edges.toList}\n{g.sections.size}"

/-! ## 1. BFS plan discovery -/

private def planGraphJson : String := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
  {\"id\":\"p0\",\"children\":[
    {\"id\":\"u2\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"u2a\",\"width\":10,\"height\":10},{\"id\":\"u2b\",\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"eu2\",\"sources\":[\"u2a\"],\"targets\":[\"u2b\"]}]},
    {\"id\":\"p_leaf\",\"width\":10,\"height\":10}
  ]},
  {\"id\":\"u0\",\"layoutOptions\":{\"elk.algorithm\":\"mrtree\"},\"children\":[{\"id\":\"u0a\",\"width\":10,\"height\":10},{\"id\":\"u0b\",\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"eu0\",\"sources\":[\"u0a\"],\"targets\":[\"u0b\"]}]},
  {\"id\":\"p1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    {\"id\":\"u3\",\"layoutOptions\":{\"elk.algorithm\":\"box\",\"elk.noLayout\":true},\"children\":[{\"id\":\"u3a\",\"width\":10,\"height\":10}]}
  ]},
  {\"id\":\"u1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"u1a\",\"width\":10,\"height\":10},{\"id\":\"u1b\",\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"eu1\",\"sources\":[\"u1a\"],\"targets\":[\"u1b\"]}]}
]}"

def planTests : Suite := suite "core.parallel.includeChildren.plan" do
  let (root, g) ← importResolved planGraphJson
  let g := g.setNodeProp root CoreOptions.HIERARCHY_HANDLING .includeChildren
  match discoverIncludeChildrenUnits g root "org.eclipse.elk.layered" with
  | none => report "discoverIncludeChildrenUnits returned some" false "got none"
  | some plan =>
    let nameOf (n : NodeId) : String := (g.node n).identifier.getD "?"
    -- BFS visits: depth 1: p0 (inherit -> pNode), u0 (algSwitch -> unit), p1 (explicit INCLUDE -> not pNode), u1 (SEPARATE -> unit);
    -- depth 2: u2 (SEPARATE -> unit), p_leaf (inherit -> pNode), u3 (NO_LAYOUT+ALGORITHM -> unit).
    checkEq "units in BFS order" (plan.units.map nameOf).toList ["u0", "u1", "u2", "u3"]
    checkEq "pNodes in BFS order" (plan.pNodes.map nameOf).toList ["p0", "p_leaf"]
    checkEq "unitPPrefix" plan.unitPPrefix.toList [1, 1, 1, 2]
    checkEq "compoundUnits" plan.compoundUnits 4
  -- malformed: mismatched parent pointer must return none
  let p0 := nodeById g "p0"
  let badParent := g.modifyNode p0 fun nd => { nd with parent := none }
  check "rejects mismatched parent" (discoverIncludeChildrenUnits badParent root "org.eclipse.elk.layered").isNone
  -- malformed: duplicate child in children array must return none
  let dupChild := g.modifyNode root fun nd => { nd with children := nd.children.push p0 }
  check "rejects duplicate child" (discoverIncludeChildrenUnits dupChild root "org.eclipse.elk.layered").isNone
  -- malformed: cycle in children array must return none
  let cyc := g.modifyNode p0 fun nd => { nd with children := nd.children.push root }
  check "rejects cycle" (discoverIncludeChildrenUnits cyc root "org.eclipse.elk.layered").isNone
  -- fewer than 2 compound units must return none
  let smallJson := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[{\"id\":\"p\",\"children\":[{\"id\":\"a\",\"width\":10,\"height\":10}]}]}"
  let (rSmall, gSmall) ← importResolved smallJson
  check "rejects 0 separate units" (discoverIncludeChildrenUnits gSmall rSmall "org.eclipse.elk.layered").isNone
  -- minMaxCuts: exact linear min-max contiguous partition (painter's partition)
  checkEq "minMaxCuts equal" (minMaxCuts #[10, 10, 10, 10] 2).toList [0, 2]
  checkEq "minMaxCuts mid dominant" (minMaxCuts #[10, 10, 100, 10, 10] 3).toList [0, 2, 3]
  checkEq "minMaxCuts trilateration" (minMaxCuts #[304, 338, 411, 333, 289, 267, 267, 39, 287] 8).toList [0, 1, 2, 3, 4, 5, 6, 8]
  checkEq "minMaxCuts tail dominant" (minMaxCuts #[1, 1, 1, 100] 2).toList [0, 3]
  checkEq "minMaxCuts more parts than units" (minMaxCuts #[5, 5] 4).toList [0, 1]
  checkEq "minMaxCuts one part" (minMaxCuts #[5, 5, 5] 1).toList [0]

/-! ## 2. Differential tests (mixed algorithms, nested INCLUDE_CHILDREN, random graphs) -/

private def nextR (s : UInt64) : UInt64 := s * 6364136223846793005 + 1442695040888963407
private def pick (s : UInt64) (n : Nat) : Nat := ((s >>> 33).toNat) % (max n 1)

private def unitAlgs : Array String :=
  #["layered", "layered", "mrtree", "force", "stress", "rectpacking", "box", "fixed", "radial"]

/-- Builds a separate compound unit (either `SEPARATE_CHILDREN` with layered, or an algorithm switch). -/
private def makeSeparateUnit (s : UInt64) (id : String) (withScale : Bool) : UInt64 × String × Array String := Id.run do
  let mut s := nextR s
  let alg := unitAlgs[pick s unitAlgs.size]!
  s := nextR s
  let m := 2 + pick s 4
  let mut children : Array String := #[]
  let mut edges : Array String := #[]
  let mut ports : Array String := #[]
  for i in [0:m] do
    s := nextR s
    let w := 12 + pick s 25
    s := nextR s
    let h := 12 + pick s 18
    children := children.push s!"\{\"id\":\"{id}_n{i}\",\"width\":{w},\"height\":{h}}"
    if i > 0 then
      s := nextR s
      let p := pick s i
      edges := edges.push s!"\{\"id\":\"{id}_e{i}\",\"sources\":[\"{id}_n{p}\"],\"targets\":[\"{id}_n{i}\"]}"
  s := nextR s
  let addPort := alg == "layered" || (alg == "force" && pick s 2 == 0)
  if addPort then
    ports := ports.push s!"\{\"id\":\"{id}_p\",\"width\":6,\"height\":6}"
    edges := edges.push s!"\{\"id\":\"{id}_ep\",\"sources\":[\"{id}_n{m - 1}\"],\"targets\":[\"{id}_p\"]}"
  let mut opts : Array String := #[]
  if alg == "layered" then
    opts := opts.push "\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\""
  else
    opts := opts.push s!"\"elk.algorithm\":\"{alg}\""
  if withScale then
    opts := opts.push "\"elk.scaleFactor\":1.25"
  let portsJson := if ports.isEmpty then "" else s!",\"ports\":[{",".intercalate ports.toList}]"
  let node := s!"\{\"id\":\"{id}\",\"layoutOptions\":\{{",".intercalate opts.toList}}{portsJson},\"children\":[{",".intercalate children.toList}],\"edges\":[{",".intercalate edges.toList}]}"
  return (s, node, ports)

/-- Random multi-depth `INCLUDE_CHILDREN` hierarchy mixing pass-through `pNodes`, depth-1 and
depth-2 separate/algorithm-switched units, ports, cross-hierarchy edges between `pNodes`, and
occasional barrier edges into a separate unit. -/
private def randomIncludeChildrenHierarchy (seed : Nat) : String := Id.run do
  let mut s := nextR (UInt64.ofNat (seed * 9973 + 29))
  let nTopUnits := 1 + pick s 3
  s := nextR s
  let nPass := 1 + pick s 2
  let mut topChildren : Array String := #[]
  let mut connectables : Array String := #[]
  let mut passLeaves : Array String := #[]
  let mut unitInnerNodes : Array String := #[]
  for i in [0:nTopUnits] do
    s := nextR s
    let (s', uJson, ps) := makeSeparateUnit s s!"tu{i}" (pick s 4 == 0)
    s := s'
    topChildren := topChildren.push uJson
    connectables := connectables.push (ps[0]?.getD s!"tu{i}")
    unitInnerNodes := unitInnerNodes.push s!"tu{i}_n0"
  for p in [0:nPass] do
    s := nextR s
    let nSubUnits := 1 + pick s 3
    let mut pChildren : Array String := #[]
    let mut pEdges : Array String := #[]
    let leafId := s!"p{p}_leaf"
    pChildren := pChildren.push s!"\{\"id\":\"{leafId}\",\"width\":20,\"height\":20}"
    passLeaves := passLeaves.push leafId
    let mut prevConn := leafId
    for j in [0:nSubUnits] do
      s := nextR s
      let uid := s!"p{p}_u{j}"
      let (s', uJson, ps) := makeSeparateUnit s uid (pick s 5 == 0)
      s := s'
      pChildren := pChildren.push uJson
      let conn := ps[0]?.getD uid
      pEdges := pEdges.push s!"\{\"id\":\"pe_{p}_{j}\",\"sources\":[\"{prevConn}\"],\"targets\":[\"{conn}\"]}"
      prevConn := conn
      connectables := connectables.push conn
      unitInnerNodes := unitInnerNodes.push s!"{uid}_n0"
    topChildren := topChildren.push s!"\{\"id\":\"p{p}\",\"children\":[{",".intercalate pChildren.toList}],\"edges\":[{",".intercalate pEdges.toList}]}"
  let mut rootEdges : Array String := #[]
  for i in [1:connectables.size] do
    rootEdges := rootEdges.push s!"\{\"id\":\"re{i}\",\"sources\":[\"{connectables[i - 1]!}\"],\"targets\":[\"{connectables[i]!}\"]}"
  -- cross-hierarchy edge between pass-through leaves
  if passLeaves.size ≥ 2 then
    rootEdges := rootEdges.push s!"\{\"id\":\"xpass\",\"sources\":[\"{passLeaves[0]!}\"],\"targets\":[\"{passLeaves[1]!}\"]}"
  -- every 4th seed: add a hierarchy-crossing edge into unit 0's interior so unit 0 acts as a barrier
  if seed % 4 == 0 && !passLeaves.isEmpty && !unitInnerNodes.isEmpty then
    rootEdges := rootEdges.push s!"\{\"id\":\"xbarrier\",\"sources\":[\"{passLeaves[0]!}\"],\"targets\":[\"{unitInnerNodes[0]!}\"]}"
  return s!"\{\"id\":\"root\",\"layoutOptions\":\{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[{",".intercalate topChildren.toList}],\"edges\":[{",".intercalate rootEdges.toList}]}"

/-- Nested `INCLUDE_CHILDREN` inside a `SEPARATE_CHILDREN` parent, and `SEPARATE_CHILDREN` +
`algorithmSwitch` inside `INCLUDE_CHILDREN`. -/
private def nestedMixedHierarchyJson : String := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[
  {\"id\":\"incA\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    {\"id\":\"pa\",\"children\":[
      {\"id\":\"ua1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"ua1_0\",\"width\":20,\"height\":20},{\"id\":\"ua1_1\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eua1\",\"sources\":[\"ua1_0\"],\"targets\":[\"ua1_1\"]}]},
      {\"id\":\"ua2\",\"layoutOptions\":{\"elk.algorithm\":\"mrtree\"},\"children\":[{\"id\":\"ua2_0\",\"width\":20,\"height\":20},{\"id\":\"ua2_1\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eua2\",\"sources\":[\"ua2_0\"],\"targets\":[\"ua2_1\"]}]}
    ]},
    {\"id\":\"ua3\",\"layoutOptions\":{\"elk.algorithm\":\"rectpacking\",\"elk.scaleFactor\":1.5},\"children\":[{\"id\":\"ua3_0\",\"width\":15,\"height\":15},{\"id\":\"ua3_1\",\"width\":25,\"height\":10}]},
    {\"id\":\"ua_nolay\",\"layoutOptions\":{\"elk.algorithm\":\"box\",\"elk.noLayout\":true,\"elk.scaleFactor\":2.0},\"width\":10,\"height\":10,\"children\":[{\"id\":\"ua_nl_c\",\"width\":5,\"height\":5}]}
  ],\"edges\":[{\"id\":\"ea1\",\"sources\":[\"ua1\"],\"targets\":[\"ua3\"]},{\"id\":\"ea2\",\"sources\":[\"ua2\"],\"targets\":[\"ua3\"]}]},
  {\"id\":\"incB\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    {\"id\":\"ub1\",\"layoutOptions\":{\"elk.algorithm\":\"force\"},\"children\":[{\"id\":\"ub1_0\",\"width\":20,\"height\":20},{\"id\":\"ub1_1\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eub1\",\"sources\":[\"ub1_0\"],\"targets\":[\"ub1_1\"]}]},
    {\"id\":\"ub2\",\"layoutOptions\":{\"elk.algorithm\":\"stress\"},\"children\":[{\"id\":\"ub2_0\",\"width\":20,\"height\":20},{\"id\":\"ub2_1\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eub2\",\"sources\":[\"ub2_0\"],\"targets\":[\"ub2_1\"]}]},
    {\"id\":\"ub3\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"ub3_0\",\"width\":20,\"height\":20},{\"id\":\"ub3_1\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eub3\",\"sources\":[\"ub3_0\"],\"targets\":[\"ub3_1\"]}]}
  ],\"edges\":[{\"id\":\"eb1\",\"sources\":[\"ub1\"],\"targets\":[\"ub2\"]},{\"id\":\"eb2\",\"sources\":[\"ub2\"],\"targets\":[\"ub3\"]}]}
],\"edges\":[{\"id\":\"eroot\",\"sources\":[\"incA\"],\"targets\":[\"incB\"]}]}"

def differentialTests : Suite := suite "core.parallel.includeChildren.differential" do
  let before ← stats
  -- nested mixed hierarchy: JSON and full arena state identical
  let sqNested ← layoutWith 1 0 nestedMixedHierarchyJson
  let parNested ← layoutWith 4 0 nestedMixedHierarchyJson
  checkEq "nested mixed JSON identical" (showResult parNested) (showResult sqNested)
  checkEq "nested mixed arena identical" (← engineFullState 4 0 nestedMixedHierarchyJson)
    (← engineFullState 1 0 nestedMixedHierarchyJson)
  -- 40 random INCLUDE_CHILDREN hierarchies
  let mut same := 0
  for seed in [1:41] do
    let json := randomIncludeChildrenHierarchy seed
    let sq ← layoutWith 1 0 json
    let par ← layoutWith 4 0 json
    if showResult sq == showResult par then same := same + 1
    else report s!"seed {seed}" false s!"{(showResult sq).take 200} vs {(showResult par).take 200}"
  checkEq "40 random INCLUDE_CHILDREN hierarchies identical" same 40
  let after ← stats
  let tm ← taskManagerAvailable
  check "parallel segments executed" (!tm || after.parallelSegments > before.parallelSegments)
  check "no fallbacks" (after.fallbacks == before.fallbacks)

/-! ## 3. Inside self loops on depth-1 and depth-2 separate units -/

private def insideSelfLoopsJson : String := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
  {\"id\":\"u0\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\",\"elk.insideSelfLoops.activate\":true},\"ports\":[{\"id\":\"u0p1\",\"width\":5,\"height\":5},{\"id\":\"u0p2\",\"width\":5,\"height\":5}],\"children\":[{\"id\":\"u0a\",\"width\":20,\"height\":20},{\"id\":\"u0b\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eu0\",\"sources\":[\"u0a\"],\"targets\":[\"u0b\"]}]},
  {\"id\":\"p0\",\"layoutOptions\":{\"elk.insideSelfLoops.activate\":true},\"ports\":[{\"id\":\"p0p1\",\"width\":5,\"height\":5},{\"id\":\"p0p2\",\"width\":5,\"height\":5}],\"children\":[
    {\"id\":\"u1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\",\"elk.insideSelfLoops.activate\":true},\"ports\":[{\"id\":\"u1p1\",\"width\":5,\"height\":5},{\"id\":\"u1p2\",\"width\":5,\"height\":5}],\"children\":[{\"id\":\"u1a\",\"width\":20,\"height\":20},{\"id\":\"u1b\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eu1\",\"sources\":[\"u1a\"],\"targets\":[\"u1b\"]}]},
    {\"id\":\"u2\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\",\"elk.insideSelfLoops.activate\":true},\"ports\":[{\"id\":\"u2p1\",\"width\":5,\"height\":5},{\"id\":\"u2p2\",\"width\":5,\"height\":5}],\"children\":[{\"id\":\"u2a\",\"width\":20,\"height\":20},{\"id\":\"u2b\",\"width\":20,\"height\":20}],\"edges\":[{\"id\":\"eu2\",\"sources\":[\"u2a\"],\"targets\":[\"u2b\"]}]}
  ],\"edges\":[
    {\"id\":\"sl_u1\",\"sources\":[\"u1p1\"],\"targets\":[\"u1p2\"],\"layoutOptions\":{\"elk.insideSelfLoops.yo\":true}},
    {\"id\":\"sl_u2\",\"sources\":[\"u2p1\"],\"targets\":[\"u2p2\"],\"layoutOptions\":{\"elk.insideSelfLoops.yo\":true}},
    {\"id\":\"eu12\",\"sources\":[\"u1p2\"],\"targets\":[\"u2p1\"]}
  ]}
],\"edges\":[
  {\"id\":\"sl_u0\",\"sources\":[\"u0p1\"],\"targets\":[\"u0p2\"],\"layoutOptions\":{\"elk.insideSelfLoops.yo\":true}},
  {\"id\":\"sl_p0\",\"sources\":[\"p0p1\"],\"targets\":[\"p0p2\"],\"layoutOptions\":{\"elk.insideSelfLoops.yo\":true}},
  {\"id\":\"eroot\",\"sources\":[\"u0p2\"],\"targets\":[\"p0p1\"]}
]}"

def insideSelfLoopTests : Suite := suite "core.parallel.includeChildren.insideSelfLoops" do
  let before ← stats
  let sq ← layoutWith 1 0 insideSelfLoopsJson
  let par ← layoutWith 4 0 insideSelfLoopsJson
  checkEq "inside self loops JSON identical" (showResult par) (showResult sq)
  checkEq "inside self loops arena identical" (← engineFullState 4 0 insideSelfLoopsJson)
    (← engineFullState 1 0 insideSelfLoopsJson)
  let after ← stats
  let tm ← taskManagerAvailable
  check "inside self loops used parallel path" (!tm || after.parallelSegments > before.parallelSegments)
  check "inside self loops had no fallbacks" (after.fallbacks == before.fallbacks)

/-! ## 4. Failure order and post-exception arena (including `pNodes` `HIERARCHY_HANDLING`) -/

private def sepUnitJson (i : Nat) (throws : Bool) : String :=
  if throws then
    s!"\{\"id\":\"u{i}\",\"layoutOptions\":\{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[\{\"id\":\"u{i}a\",\"width\":10,\"height\":10,\"layoutOptions\":\{\"elk.layered.layering.layerConstraint\":\"FIRST_SEPARATE\"}},\{\"id\":\"u{i}b\",\"width\":10,\"height\":10,\"layoutOptions\":\{\"elk.layered.layering.layerConstraint\":\"FIRST_SEPARATE\"}}],\"edges\":[\{\"id\":\"u{i}e\",\"sources\":[\"u{i}b\"],\"targets\":[\"u{i}a\"]}]}"
  else
    s!"\{\"id\":\"u{i}\",\"layoutOptions\":\{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[\{\"id\":\"u{i}a\",\"width\":10,\"height\":10},\{\"id\":\"u{i}b\",\"width\":10,\"height\":10},\{\"id\":\"u{i}c\",\"width\":10,\"height\":10}],\"edges\":[\{\"id\":\"u{i}e\",\"sources\":[\"u{i}a\"],\"targets\":[\"u{i}b\"]},\{\"id\":\"u{i}f\",\"sources\":[\"u{i}b\"],\"targets\":[\"u{i}c\"]}]}"

/-- Interleaved `pNodes` and 6 separate units across depths 1 and 2.
BFS order:
  depth 1: `p0` (pNode 0), `u0` (unit 0), `p1` (pNode 1), `u1` (unit 1), `p2` (pNode 2)
  depth 2: `u2` (unit 2, under `p0`), `u3` (unit 3, under `p0`), `p3` (pNode 3, under `p1`),
           `u4` (unit 4, under `p1`), `u5` (unit 5, under `p2`), `p4` (pNode 4, under `p2`).
Every `pNode` has unset (`INHERIT`) `HIERARCHY_HANDLING`, so `engineFullState` directly verifies
that `pNodes` after the first failing unit stay untouched (`none`)! -/
private def failingIncludeChildrenGraph (throwing : List Nat) : String :=
  let u (i : Nat) := sepUnitJson i (throwing.contains i)
  s!"\{\"id\":\"root\",\"layoutOptions\":\{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    \{\"id\":\"p0\",\"children\":[{u 2},{u 3}]},
    {u 0},
    \{\"id\":\"p1\",\"children\":[\{\"id\":\"p3\",\"width\":10,\"height\":10},{u 4}]},
    {u 1},
    \{\"id\":\"p2\",\"children\":[{u 5},\{\"id\":\"p4\",\"width\":10,\"height\":10}]}
  ]}"

def failureTests : Suite := suite "core.parallel.includeChildren.failures" do
  let n := 6
  let before ← stats
  let mut patterns : Array (List Nat) := #[]
  for i in [0:n] do patterns := patterns.push [i]
  for i in [0:n] do
    for j in [i + 1:n] do patterns := patterns.push [i, j]
  patterns := patterns.push (List.range n)
  for p in patterns do
    let json := failingIncludeChildrenGraph p
    let sq ← layoutWith 1 0 json
    let par ← layoutWith 4 0 json
    let first := p.head!
    checkEq s!"throwing {p}" (showResult par) (showResult sq)
    check s!"throwing {p}: names u{first}" (((showResult sq).splitOn s!"u{first}.u{first}a").length == 2)
    checkEq s!"throwing {p}: full arena + pNode HIERARCHY_HANDLING" (← engineFullState 4 0 json)
      (← engineFullState 1 0 json)
  let after ← stats
  let tm ← taskManagerAvailable
  check "failures went through parallel path" (!tm || after.failures > before.failures)

/-! ## 5. Domain-violation fallback & unknown-algorithm barrier safety -/

private def snapshotArena (g : ElkGraph) : String :=
  let nodes := g.nodes.map fun n =>
    let hh := match n.props.get CoreOptions.HIERARCHY_HANDLING with
      | some h => toString (repr h)
      | none => "none"
    s!"{n.identifier}:{n.x},{n.y}|hh={hh}"
  toString nodes.toList

def fallbackTests : Suite := suite "core.parallel.includeChildren.fallback" do
  let json := failingIncludeChildrenGraph []
  let (root, g0) ← importResolved json
  let g0 := g0.setNodeProp root CoreOptions.HIERARCHY_HANDLING .includeChildren
  let p2 := nodeById g0 "p2"
  let u4 := nodeById g0 "u4"
  -- A mock unit that illegally writes `p2.x := p2.x + 1.0` when laying out `u4` (outside `u4`'s
  -- domain), triggering fallback!
  let badUnit (throwAt : Option NodeId) (n : NodeId) : ElkM Unit := do
    RecursiveGraphLayoutEngine.evaluateHierarchyHandlingInheritance n
    if n == u4 then
      ElkM.modifyNode p2 fun nd => { nd with x := nd.x + 1.0 }
    if throwAt == some n then
      throw (IO.userError "mock failure")
    ElkM.modifyNode n fun nd => { nd with x := nd.x + 2.0 }
    ElkM.setNodeProp n CoreOptions.HIERARCHY_HANDLING .separateChildren
  -- sequential reference runner
  let runSeq (throwAt : Option NodeId) : IO (String × String) := do
    let (res, g) ← ((do
      try
        let mut queue : Array NodeId := (← ElkM.getNode root).children
        let mut head := 0
        while head < queue.size do
          let n := queue[head]!
          head := head + 1
          RecursiveGraphLayoutEngine.evaluateHierarchyHandlingInheritance n
          let nd ← ElkM.getNode n
          let stopH := nd.props.getD CoreOptions.HIERARCHY_HANDLING .separateChildren == .separateChildren
          if stopH then badUnit throwAt n
          else for gc in nd.children do queue := queue.push gc
        pure "ok"
      catch e => pure (toString e) : ElkM String).run g0)
    return (res, snapshotArena g)
  let runPar (throwAt : Option NodeId) : IO (String × String) := do
    let previous ← minWorkRef.get
    minWorkRef.set 0
    try
      withThreads 4 do
        let (res, g) ← ((do
          try
            let some _ ← layoutIncludeChildren? root "org.eclipse.elk.layered" Elk.Core.Util.ProgressMonitor.null
                RecursiveGraphLayoutEngine.evaluateHierarchyHandlingInheritance (badUnit throwAt) (fun _ u => u)
              | pure "returned none"
            pure "ok"
          catch e => pure (toString e) : ElkM String).run g0)
        return (res, snapshotArena g)
    finally minWorkRef.set previous
  let before ← stats
  let (sqRes, sqArena) ← runSeq none
  let (parRes, parArena) ← runPar none
  checkEq "fallback success result" parRes sqRes
  checkEq "fallback success arena" parArena sqArena
  -- fallback followed by exception on u4: pNodes after u4 (p4) must remain untouched!
  let (sqErrRes, sqErrArena) ← runSeq (some u4)
  let (parErrRes, parErrArena) ← runPar (some u4)
  checkEq "fallback exception result" parErrRes sqErrRes
  checkEq "fallback exception arena + pNode HIERARCHY_HANDLING" parErrArena sqErrArena
  let after ← stats
  let tm ← taskManagerAvailable
  check "fallback counter incremented" (!tm || after.fallbacks ≥ before.fallbacks + 2)
  -- unknown-algorithm barrier safety: `test.engine.compound` unit before two layered units
  let unkId := "test.engine.compound"
  if (← LayoutMetaDataService.getAlgorithmData unkId).isNone then
    let data : LayoutAlgorithmData := { id := unkId, name := "Test Compound Box" }
    LayoutMetaDataService.registerAlgorithm (data.addSupportedFeature .compound)
  LayoutProvider.register unkId (fun _ => Elk.Core.Util.BoxLayoutProvider.provider)
  let unkJson := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"layered\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    {\"id\":\"unk\",\"layoutOptions\":{\"elk.algorithm\":\"test.engine.compound\"},\"children\":[{\"id\":\"ua\",\"width\":10,\"height\":10},{\"id\":\"ub\",\"width\":10,\"height\":10}]},
    {\"id\":\"u1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"u1a\",\"width\":10,\"height\":10},{\"id\":\"u1b\",\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"eu1\",\"sources\":[\"u1a\"],\"targets\":[\"u1b\"]}]},
    {\"id\":\"u2\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"u2a\",\"width\":10,\"height\":10},{\"id\":\"u2b\",\"width\":10,\"height\":10}],\"edges\":[{\"id\":\"eu2\",\"sources\":[\"u2a\"],\"targets\":[\"u2b\"]}]}
  ]}"
  let (rUnk, gUnk) ← importResolved unkJson
  let gUnk := gUnk.setNodeProp rUnk CoreOptions.HIERARCHY_HANDLING .includeChildren
  let prevW ← minWorkRef.get
  minWorkRef.set 0
  let unkOpt ← try
      withThreads 4 do
        let (opt, _) ← (layoutIncludeChildren? rUnk "org.eclipse.elk.layered" Elk.Core.Util.ProgressMonitor.null
          RecursiveGraphLayoutEngine.evaluateHierarchyHandlingInheritance (fun _ => pure ()) (fun _ u => u)).run gUnk
        pure opt
    finally minWorkRef.set prevW
  check "unknown-algorithm barrier returns none" unkOpt.isNone
  checkEq "unknown-algorithm layout identical" (showResult (← layoutWith 4 0 unkJson))
    (showResult (← layoutWith 1 0 unkJson))
  -- nested INCLUDE_CHILDREN inside algorithm-switched units: root uses `test.engine.compound` with
  -- `INCLUDE_CHILDREN`, two switched `layered` children inherit `INCLUDE_CHILDREN` before being
  -- reset to `SEPARATE_CHILDREN` afterwards, and each contains two `SEPARATE_CHILDREN` sub-units
  let nestedSwitchJson := "{\"id\":\"root\",\"layoutOptions\":{\"elk.algorithm\":\"test.engine.compound\",\"elk.hierarchyHandling\":\"INCLUDE_CHILDREN\"},\"children\":[
    {\"id\":\"sw0\",\"layoutOptions\":{\"elk.algorithm\":\"layered\"},\"children\":[
      {\"id\":\"sw0_u0\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"sw0_a0\",\"width\":15,\"height\":15},{\"id\":\"sw0_a1\",\"width\":15,\"height\":15}],\"edges\":[{\"id\":\"esw0_0\",\"sources\":[\"sw0_a0\"],\"targets\":[\"sw0_a1\"]}]},
      {\"id\":\"sw0_u1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"sw0_b0\",\"width\":15,\"height\":15},{\"id\":\"sw0_b1\",\"width\":15,\"height\":15}],\"edges\":[{\"id\":\"esw0_1\",\"sources\":[\"sw0_b0\"],\"targets\":[\"sw0_b1\"]}]}
    ],\"edges\":[{\"id\":\"esw0\",\"sources\":[\"sw0_u0\"],\"targets\":[\"sw0_u1\"]}]},
    {\"id\":\"sw1\",\"layoutOptions\":{\"elk.algorithm\":\"layered\"},\"children\":[
      {\"id\":\"sw1_u0\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"sw1_a0\",\"width\":15,\"height\":15},{\"id\":\"sw1_a1\",\"width\":15,\"height\":15}],\"edges\":[{\"id\":\"esw1_0\",\"sources\":[\"sw1_a0\"],\"targets\":[\"sw1_a1\"]}]},
      {\"id\":\"sw1_u1\",\"layoutOptions\":{\"elk.hierarchyHandling\":\"SEPARATE_CHILDREN\"},\"children\":[{\"id\":\"sw1_b0\",\"width\":15,\"height\":15},{\"id\":\"sw1_b1\",\"width\":15,\"height\":15}],\"edges\":[{\"id\":\"esw1_1\",\"sources\":[\"sw1_b0\"],\"targets\":[\"sw1_b1\"]}]}
    ],\"edges\":[{\"id\":\"esw1\",\"sources\":[\"sw1_u0\"],\"targets\":[\"sw1_u1\"]}]}
  ]}"
  let beforeSw ← stats
  checkEq "nested switch INCLUDE_CHILDREN JSON identical" (showResult (← layoutWith 4 0 nestedSwitchJson))
    (showResult (← layoutWith 1 0 nestedSwitchJson))
  checkEq "nested switch INCLUDE_CHILDREN arena identical" (← engineFullState 4 0 nestedSwitchJson)
    (← engineFullState 1 0 nestedSwitchJson)
  let afterSw ← stats
  check "nested switch ran parallel segments" (!tm || afterSw.parallelSegments > beforeSw.parallelSegments)
  check "nested switch had no fallbacks" (afterSw.fallbacks == beforeSw.fallbacks)

def suites : Array Suite :=
  #[planTests, differentialTests, insideSelfLoopTests, failureTests, fallbackTests]

end Tests.Core.ParallelIncludeChildren
