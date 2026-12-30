import DeadlineGraph
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.DeadlineGraph.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def parked : V := .int 0
def fork : V := .int 1
def trap : V := .int 2

def isAt (v : V) : Core := .op .eq [.var 0, .lit v]
def avoidTrap : Core := .op .ne [.var 0, .lit trap]
def yes : Core := .lit (.bool true)
def park : Act := .ret (.lit parked)
def chooseBranch : Act := .require (isAt fork) (.arms [park, .ret (.lit trap)])
def bothStarts : Act := .arms [park, .ret (.lit fork)]
def duty : Clause := ⟨false, 0⟩

/-- Only the fork has successors. The identity refinement checks both starts
and both outgoing steps. The weak action is enabled even at the trap. -/
def fixture (starts : List V := [parked, fork]) (constraints : List Constraint := [])
    (inv : Core := yes) (step : Core := yes) (opening : Act := bothStarts)
    (nextSpec : Act := chooseBranch) (action : Act := park) : TemporalContext :=
  let p : Program := ⟨.full, ⟨[inv, step], [chooseBranch], []⟩, 0, [0], .int, false, false, none, starts⟩
  let s : StepContext := ⟨⟨p, constraints⟩, p, some ⟨0, ["allowed"]⟩, [⟨0, "allowed", 1⟩]⟩
  let r : Refined := ⟨⟨1, 0⟩, ⟨[.var 0], [opening, nextSpec], []⟩, 0, 0, 1, 0⟩
  ⟨⟨s, [(r.at_, .selected)], [r]⟩, ⟨⟨[], [action], []⟩, [duty]⟩, [], []⟩

def model : TemporalContext := fixture (starts := [parked, fork])
def deadline : JudgedP :=
  ⟨⟨2, 0⟩, ⟨[isAt fork, isAt trap], [], []⟩, .within 1 (.atom 0) (.atom 1)⟩
def states : Tree := .node (.node .leaf parked .leaf) fork (.node .leaf trap .leaf)
def witness : Loop V := ⟨[fork], parked, []⟩
def other : Loop V := ⟨[fork], trap, []⟩
def idle : Loop V := ⟨[], trap, []⟩

theorem two_starts : complete model deadline states = true := by decide +kernel

theorem coverage : ∀ v, Reached model.base v → states.Mem v :=
  (complete_sound two_starts).covered

theorem missing_start :
    let short := Tree.node .leaf parked (.node .leaf trap .leaf)
    clean model.base short short = true ∧ complete model deadline short = false := by decide +kernel

theorem missing_successor :
    let short := Tree.node .leaf parked (.node .leaf fork .leaf)
    model.base.starts.all short.has = true ∧ complete model deadline short = false := by decide +kernel

theorem only_start :
    complete (fixture [parked]) deadline (.node .leaf parked .leaf) = true ∧
    complete (fixture [parked]) deadline .leaf = false ∧
    complete (fixture []) deadline states = false := by decide +kernel

theorem constrained :
    complete (fixture (constraints := [⟨⟨.state, 0, "allowed"⟩, 0⟩])) deadline states = false := by
  decide +kernel

/-- The witness still replays when the other branch fails. -/
def replays (c : TemporalContext) (j : JudgedP) : Bool :=
  c.fairly witness && (PastContext.mk c [j]).refutes j witness ⟨0, 1⟩

theorem off_path_diagnostic :
    let c := fixture (inv := avoidTrap)
    replays c deadline = true ∧ c.base.diagnostic trap = .ok (some (.predicateFalse 0)) ∧
    complete c deadline states = false := by decide +kernel

theorem off_path_step :
    let c := fixture (step := avoidTrap)
    replays c deadline = true ∧ c.refined.steps.judge ⟨fork, trap⟩ = .ok (some (.stepPropertyFalse 0)) ∧
    complete c deadline states = false := by decide +kernel

theorem broken_opening :
    let c := fixture (opening := park)
    c.refined.opens fork = .ok (some ⟨1, 0⟩) ∧ complete c deadline states = false := by decide +kernel

theorem broken_refinement :
    let c := fixture (nextSpec := park)
    replays c deadline = true ∧ c.refined.moves ⟨fork, trap⟩ = .ok (some ⟨1, 0⟩) ∧
    complete c deadline states = false := by decide +kernel

/-- Both reads are false. Only the first has a Boolean answer. -/
theorem unanswered_atom :
    let j := { deadline with table := ⟨[.ite (isAt trap) .unused (isAt fork), isAt trap], [], []⟩ }
    deadline.truth 0 trap = .ok false ∧ deadline.reads 0 trap = false ∧
    j.reads 0 trap = false ∧ j.answered trap = false ∧ replays model j = true ∧
    complete model j states = false := by decide +kernel

theorem unanswered_action :
    let c := fixture (action := .ite (isAt trap) .unused park)
    replays c deadline = true ∧ c.fairness.answered trap = false ∧
    complete c deadline states = false := by decide +kernel

/-- The unchosen suffix stutters where there is no raw step. -/
theorem other_suffix :
    model.base.Behaves other.run ∧
    ∀ i, model.refined.moves ⟨other.run i, other.run (i + 1)⟩ = .ok none ∧
      deadline.Answers (other.run i) ∧ model.fairness.Answers (other.run i) := by
  have legalRun : ({ model with fairness := Fairness.none } : TemporalContext).fairly other = true := by
    decide +kernel
  have b : model.base.Behaves other.run := ⟨by decide +kernel, (TemporalContext.fairly_sound legalRun).1⟩
  have checks := (complete_sound two_starts).behavior b
  exact ⟨b, fun i => (checks.2 i).2.2.2⟩

/-- A fair progressing miss and a reachable state without any fair
continuation coexist in the very same accepted graph. -/
theorem clean_trap :
    Checked model deadline states ∧
    model.base.Behaves witness.run ∧ model.fairness.Fair witness.run ∧
    model.base.Progresses witness.run ∧ ¬ deadline.Sat witness.run ∧
    Reached model.base trap ∧ ¬ model.Continues trap := by
  have fair : model.fairly witness = true := by decide +kernel
  have bad : (PastContext.mk model [deadline]).refutes deadline witness ⟨0, 1⟩ = true := by
    decide +kernel
  have miss := PastContext.refutes_sound bad
  have reached : Reached model.base trap :=
    .step (.start (show fork ∈ model.base.starts by decide +kernel)) (by decide +kernel)
  refine ⟨complete_sound two_starts, miss.behaves, (TemporalContext.fairly_sound fair).2,
    miss.about, miss.fails, reached, ?_⟩
  rintro ⟨σ, start, runs, kept⟩
  have dead : model.base.edges trap = [] := by decide +kernel
  have fixed : ∀ i, σ i = trap := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      rcases runs i with same | edge
      · exact same.trans ih
      · rw [ih, dead] at edge
        cases edge
  have broken : model.fairness.broken idle duty = true := by decide +kernel
  have eq : σ = idle.run := by
    funext i
    simp [fixed, idle, Loop.run, Loop.after]
  rw [eq] at kept
  exact Fairness.broken_sound broken (kept duty List.mem_cons_self)

open Lean in
run_cmd do
  for root in [``complete_sound, ``Checked.move, ``Checked.behavior, ``two_starts, ``coverage,
      ``missing_start, ``missing_successor, ``only_start, ``constrained, ``off_path_diagnostic,
      ``off_path_step, ``broken_opening, ``broken_refinement, ``unanswered_atom, ``unanswered_action,
      ``other_suffix, ``clean_trap] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineGraph.Controls
