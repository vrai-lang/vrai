import MarkFeed
import V11RefineSearch
import Surface.Json
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.Compiled.MarkFeed.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

open Lean in
run_cmd do
  for root in [``closedP, ``holdsW, ``violationW, ``exclusiveW] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected dependency {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

def fixture (file : String) : IO Surface.Graph := do
  let json ← IO.FS.readFile (file ++ ".json")
  let g ← IO.ofExcept (Lean.Json.parse json >>= Surface.decodeGraph)
  unless g.entry == file && g.files.map (·.path) == [file] do
    throw (IO.userError s!"unexpected graph paths for {file}")
  return g

def v (n : Int) : V := .con 0 [.int n]

structure Input where
  graph : Surface.Graph
  model : String
  context : BranchContext
  closed : Tree × List V

-- The existing exploration is a controls-only stand-in for the shared frontier.
def load (g : Surface.Graph) (m : String) : IO Input := do
  unless g.lowered.lookup m == some none do throw (IO.userError s!"lowering failed for {m}")
  let .ok c := readW g m | throw (IO.userError s!"readW failed for {m}")
  let .closed vs := Search.exploreR c.older.older.refined 4096 | throw (IO.userError s!"cover failed for {m}")
  return ⟨g, m, c, build vs, vs⟩

-- Re-read the graph for each candidate. Use the same closure and
-- certificate premises as the checker, including on a refutation.
def checked (i : Input) (candidate : Candidate) : Bool :=
  let (tree, x, failure) := candidate
  match rd : readW i.graph i.model with
  | .error _ => false
  | .ok c =>
    if let [j] := c.judged then
    if e : c.older.older.refined.steps.context.constraints.isEmpty = true then
    if f : c.older.older.refined.steps.properties.isEmpty = true then
    if a : c.base.starts.all tree.has = true then
    if d : clean c.base tree tree = true then
    if o : opensAll c.older.older.refined = true then
    if r : tree.every (goodR c.older.older.refined tree) = true then
      let b : BoundW i.graph i.model c.base.scope c := ⟨rd, rfl⟩
      let safe := closedP (boundP_of_boundW b)
        ⟨List.isEmpty_iff.mp e, List.isEmpty_iff.mp f⟩ a d o r
      match failure with
      | none =>
        if h : provesW c j.at_ tree x = true then
          let _proof : SafeW i.graph i.model c.base.scope [] [] [j.at_] :=
            holdsW b ((safeW_nil b).mpr safe) a d h
          true
        else false
      | some (.run _) => false
      | some w =>
        if h : failsW c j.at_ tree x w = true then
          let _proof : ViolationW i.graph i.model c.base.scope j.at_ w := violationW b safe a d h
          true
        else false
    else false else false else false else false else false else false else false

def limits : Budget := ⟨4096, 4096, 64, 100000⟩

def describe : Option Failing → String
  | none => "holds"
  | some (.start w) => s!"start {w.toJson.compress}"
  | some (.path ws) => s!"path (last first) {ws.map (·.toJson.compress)}"
  | some (.run _) => "unexpected run"

def expect (i : Input) (want : Option Failing) : IO Candidate := do
  let e ← match supply limits i.context i.closed with
    | .ok e => pure e
    | .error why => throw (IO.userError s!"{i.model} refused {repr why}, expected {describe want}")
  let detail := s!"{i.model} expected={describe want} actual={describe e.2.2}"
  unless e.2.2 = want do throw (IO.userError detail)
  unless checked i e do throw (IO.userError s!"{detail} rejected by replay")
  IO.println s!"PASS {detail} checked"
  return e

def probe (label : String) (want got : Bool) : IO Unit := do
  let detail := s!"{label} expected={want} actual={got}"
  unless want == got do throw (IO.userError s!"FAIL {detail}")
  IO.println s!"PASS {detail}"

def refusal (i : Input) (want : Stop) (lim : Budget := limits) : IO Unit := do
  match supply lim i.context i.closed with
  | .ok e => throw (IO.userError s!"{i.model} expected {repr want}, got {describe e.2.2}")
  | .error got =>
    let detail := s!"{i.model} expected={repr want} actual={repr got}"
    unless want = got do throw (IO.userError detail)
    IO.println s!"PASS {detail}"

def start (n : Int) := some (Failing.start (v n))
def path (ns : List Int) := some (Failing.path (ns.reverse.map v))

-- Sweep the shared work budget past the first complete answer. Every
-- earlier result must be exhaustion, even with the ranks already built.
def sweep (i : Input) (want : Option Failing) : IO Unit := do
  for n in [:256] do
    match supply { limits with work := n } i.context i.closed with
    | .error (.exhausted _) => pure ()
    | .error why => throw (IO.userError s!"unexpected {repr why} at work {n}")
    | .ok e =>
      unless n > 0 && decide (e.2.2 = want) && checked i e do throw (IO.userError s!"bad answer at work {n}")
      IO.println s!"PASS {i.model} expected=exhaustion then {describe want} actual=exhausted below {n}, {describe e.2.2} checked"
      return
  throw (IO.userError s!"{i.model} never completed")

def original : IO Unit := do
  let g ← fixture "paths.spock"
  -- paths.spock:53 reaches 1 from 0, :54 cycles 0,2 with no goal,
  -- :50 violates small at 2. Expected paths here are initial first.
  let yes ← load g "can_visit_ok"
  let no ← load g "can_visit_bad"
  let bad ← load g "stays_small_bad"
  let (ty, my, _) ← expect yes none
  let (tn, mn, _) ← expect no (start 0)
  let (tb, mb, _) ← expect bad (path [0, 2])
  -- Lines 39–48, 51–52, 55–62. Only the failing outer always
  -- (line 42) has a path, already false at its first state.
  for name in ["both", "implies_goal", "avoids", "either", "at_goal", "must_visit",
      "immediate", "safe_cycle", "both_soon", "before_limit"] do
    let _ ← expect (← load g (name ++ "_ok")) none
    let _ ← expect (← load g (name ++ "_bad")) (if name == "implies_goal" then path [0] else start 0)
  let _ ← expect (← load g "stays_small_ok") none

  let onlyGoal := Marks.ranked (.node .leaf (v 1) 0 .leaf) .leaf
  probe "forged false mark" false (checked yes (ty, onlyGoal, start 0))
  let cycle := Marks.ranked (.node (.node .leaf (v 0) 1 .leaf) (v 2) 2 .leaf) .leaf
  probe "circular ranks on 0-2-0" false (checked no (tn, cycle, none))
  let must ← load g "must_visit_bad"
  probe "circular forces on 0-2-0" false (checked must (tn, cycle, none))
  probe "reversed violation" false (checked bad (tb, mb, path [2, 0]))
  let lone := build [v 0]
  -- Both certificates fit locally on the truncated cover. Closure must reject them.
  probe "dropped successor holds" false (checked yes (lone, my, none))
  probe "dropped successor fails" false (checked no (lone, mn, start 0))
  refusal { no with closed := (lone, [v 0]) } .cover
  refusal { no with closed := (tn, [v 0, v 0]) } .cover
  refusal { yes with closed := (ty, [v 0]) } .cover
  refusal yes (.exhausted "passes") { limits with passes := 0 }
  refusal bad (.exhausted "path") { limits with path := 1 }
  sweep yes none
  sweep no (start 0)
  sweep bad (path [0, 2])
  let [j] := yes.context.judged | throw (IO.userError "missing property")
  let .gap reason := eval j.table 0 [] (.lit (v 0)) | throw (IO.userError "expected evaluator gap")
  probe "V11Core.lean:822 evaluator fuel timeout" true (decide (Stop.ofGap reason = .timeout))

-- On extra.spock:5–7, ignoring self loops, 0 goes directly to 1 or
-- via 2. The goal is 1. The shortest rank is 1, the slowest is 2.
def forkRanks (n : Nat) : Map Nat :=
  .node (.node .leaf (v 0) n .leaf) (v 1) 0 (.node .leaf (v 2) 1 .leaf)

def distances (g : Surface.Graph) : IO Unit := do
  let quick ← load g "quick"
  let late ← load g "late"
  let (t, .ranked near _, _) ← expect quick none | throw (IO.userError "missing closest")
  let (u, .ranked slow _, _) ← expect late (path [0, 2]) | throw (IO.userError "missing slowest")
  let _ ← expect (← load g "enough") none
  let _ ← expect (← load g "unsafe_path") (path [0, 1])
  probe "closest 1, slowest 2" true (near.find (v 0) == some 1 && slow.find (v 0) == some 2)
  let steps := legal.steps quick.context.base
  let goal := fun w : V => w.same (v 1)
  let high := forkRanks 2
  let higher := forkRanks 3
  probe "inflation still satisfies nears" true (t.every (nears steps high goal))
  probe "closest rejects inflated 2" false (checked quick (t, .ranked high .leaf, start 0))
  probe "inflation still satisfies forces" true (t.every (forces steps higher goal))
  probe "slowest rejects inflated 3" false (checked late (u, .ranked higher .leaf, path [0, 2]))
  probe "forces rejects shortcut" false (checked late (u, .ranked near .leaf, none))
  probe "deadline path too short" false (checked late (u, .ranked slow .leaf, path [0]))
  probe "deadline path stutters" false (checked late (u, .ranked slow .leaf, path [0, 0]))
  refusal late (.exhausted "passes") { limits with passes := 1 }
  refusal late (.exhausted "path") { limits with path := 1 }
  let _ ← expect { late with closed := (late.closed.1, late.closed.2.reverse) } (path [0, 2])
  pure ()

-- The normal frontier never returns a cover for broken transitions.
-- Present the proposed singleton anyway and demand a refusal.
def singleton (g : Surface.Graph) (model : String) : IO Input := do
  let .ok c := readW g model | throw (IO.userError s!"readW failed for {model}")
  return ⟨g, model, c, build [v 0], [v 0]⟩

def controls : IO Unit := do
  original
  let g ← fixture "extra.spock"
  distances g
  -- Lines 26–35 exercise nested operators, no successors, several
  -- initial states, errors in the last atom, and two duties.
  let nested ← load g "nested"
  let _ ← expect nested none
  refusal nested (.exhausted "depth") { limits with depth := 4 }
  let _ ← expect (← load g "dead_end") (start 0)
  let _ ← expect (← load g "dead_bound") (start 0)
  refusal (← singleton g "deadlock_error") .stateFailure
  let two ← load g "two_starts"
  let (t, m, _) ← expect two (start 2)
  probe "only first start" false (checked two (t, m, none))
  let _ ← expect (← load g "all_starts") none
  refusal (← load g "atom_fault") .fault
  refusal (← singleton g "step_fault") .fault
  refusal (← load g "atom_gap") .gap
  refusal (← load g "two_duties") .unsupported

end F0.V11.Compiled.MarkFeed.Controls

def main : IO Unit := F0.V11.Compiled.MarkFeed.Controls.controls
