import DeadlineWays
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.DeadlineWays.Controls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

def initial : V := .int 0
def middle : V := .int 1
def doneState : V := .int 2

def fixture (step action : Act) (strong : Bool) (starts : List V := [initial]) : TemporalContext :=
  let p : Program := ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, starts⟩
  let f : Fairness := ⟨⟨[], [action], []⟩, [⟨strong, 0⟩]⟩
  ⟨⟨⟨⟨p, []⟩, p, none, []⟩, [], []⟩, f, [], []⟩

def atState (v : V) : Core := .op .eq [.var 0, .lit v]

def quick : JudgedP :=
  ⟨⟨0, 0⟩, ⟨[atState initial, atState doneState], [], []⟩, .within 1 (.atom 0) (.atom 1)⟩

def pair : Tree := .node .leaf initial (.node .leaf doneState .leaf)
def budgetOne : Deadline := ⟨1, .node .leaf initial 1 (.node .leaf doneState 0 .leaf)⟩
def finish : Act := .ret (.lit doneState)
def direct := fixture finish finish false
def park : Way := .loop ⟨[], doneState, []⟩
def route (x y : Way) : Map Way := .node .leaf initial x (.node .leaf doneState y .leaf)
def ranked := route (.step 1 doneState) park

/-- The terminal state has an actual next edge, and that edge cannot change it. -/
theorem terminal :
    direct.base.edges doneState = [doneState] ∧
    positive direct quick pair ranked budgetOne = true := by decide +kernel

theorem direct_behavior :
    ∃ σ, direct.base.Behaves σ ∧ direct.fairness.Fair σ ∧ direct.base.Progresses σ ∧ quick.Sat σ := by
  have starts : direct.base.starts.all pair.has = true := by decide +kernel
  have body : clean direct.base pair pair = true := by decide +kernel
  exact (positive_sound (reached_mem (p := direct.base) (all := pair) starts body) terminal.2).2.1

def roundTrip : Loop V := ⟨[], initial, [doneState]⟩
def toggle : Act := .ite (atState initial) finish (.ret (.lit initial))
def cycling := fixture toggle (.ret (.lit initial)) true

/-- The strong action is taken on the closing edge. -/
theorem fair_cycle :
    positive cycling quick pair (route (.loop roundTrip) (.step 1 initial)) budgetOne = true := by
  decide +kernel

/-- Only the closing edge is absent. It would satisfy the same fairness clause. -/
theorem broken_close :
    direct.base.goes initial doneState = true ∧ direct.base.goes doneState initial = false ∧
    goesOn direct.base roundTrip = true ∧
    (direct.fairness.clauses.all (direct.fairness.kept roundTrip)) = true ∧
    covers direct pair (route (.loop roundTrip) park) = false := by decide +kernel

theorem missing_way :
    covers direct pair (.node .leaf doneState park .leaf) = false := by decide +kernel

theorem equal_rank :
    covers direct pair (route (.step 0 doneState) park) = false := by decide +kernel

theorem illegal_step :
    leadsOn direct ranked doneState (.step 2 initial) = false := by decide +kernel

def idle : Loop V := ⟨[], initial, []⟩
/-- The old check accepts parking at 0 even though 0 can change to 2.
The good cycle in the same context cannot validate this particular map. -/
theorem fair_idle :
    let ways := route (.loop idle) (.step 1 initial)
    closes cycling pair ways = true ∧ covers cycling pair ways = false := by decide +kernel

def escape : Act := .ite (atState doneState) (.ret (.lit middle)) (.ret (.var 0))
def forked := fixture (.arms [toggle, escape]) escape true

/-- At 0 the strong action is disabled. At 2 it demands 1, so 0,2,0,...
changes legally but fails fairness. Neither candidate satisfies both checks. -/
theorem rejected_loops :
    leads forked .leaf initial (.loop idle) = true ∧
    goesOn forked.base idle = false ∧
    leadsOn forked .leaf initial (.loop idle) = false ∧
    goesOn forked.base roundTrip = true ∧
    leadsOn forked .leaf initial (.loop roundTrip) = false := by decide +kernel

theorem separate_witnesses :
    forked.base.Behaves idle.run ∧ forked.fairness.Fair idle.run ∧
    ¬ forked.base.Progresses idle.run ∧
    forked.base.Behaves roundTrip.run ∧ forked.base.Progresses roundTrip.run ∧
    ¬ forked.fairness.Fair roundTrip.run := by
  have fair : forked.fairly idle = true := by decide +kernel
  obtain ⟨runs, kept⟩ := TemporalContext.fairly_sound fair
  have legalCycle : ({ forked with fairness := Fairness.none } : TemporalContext).fairly roundTrip = true := by
    decide +kernel
  refine ⟨⟨List.mem_cons_self, runs⟩, kept, ?_,
    ⟨List.mem_cons_self, (TemporalContext.fairly_sound legalCycle).1⟩,
    goesOn_sound rejected_loops.2.2.2.1, ?_⟩
  · intro h
    obtain ⟨m, _, event⟩ := h 0
    have fixed (i : Nat) : idle.run i = initial := by simp [idle, Loop.run, Loop.after]
    rw [fixed, fixed] at event
    exact event.elim (fun ne => ne rfl) (fun dead =>
      (by decide : doneState ≠ initial) (dead doneState (by decide +kernel)))
  · intro h
    have broken : forked.fairness.broken roundTrip ⟨true, 0⟩ = true := by decide +kernel
    exact Fairness.broken_sound broken (h _ List.mem_cons_self)

/-- A legal ranked continuation via 1 cannot repair the missed one-change deadline. -/
theorem late_detour :
    let step := Act.ite (atState initial) (.ret (.lit middle)) finish
    let c := fixture step step false
    let all := Tree.node (.node .leaf initial .leaf) middle (.node .leaf doneState .leaf)
    let ways := Map.node (.node .leaf initial (Way.step 2 middle) .leaf) middle
      (.step 1 doneState) (.node .leaf doneState park .leaf)
    let d : Deadline := ⟨1, .node (.node .leaf initial 1 .leaf) middle 1 (.node .leaf doneState 0 .leaf)⟩
    covers c all ways = true ∧ positive c quick all ways d = false := by decide +kernel

theorem empty_starts :
    positive (fixture finish finish false []) quick pair ranked budgetOne = false := by decide +kernel

/-- The action has no answer at the predecessor only, outside the checked loop. -/
theorem unanswered :
    let c := fixture finish (.ite (atState initial) .unused finish) false
    covers c pair ranked = true ∧ positive c quick pair ranked budgetOne = false ∧
    positive direct { quick with table := ⟨[], [], []⟩ } pair ranked budgetOne = false := by decide +kernel

open Lean in
run_cmd do
  for root in [``Continues.before, ``covers_sound, ``positive_sound, ``terminal, ``direct_behavior,
      ``fair_cycle, ``broken_close, ``missing_way, ``equal_rank, ``illegal_step, ``fair_idle, ``rejected_loops,
      ``separate_witnesses, ``late_detour, ``empty_starts, ``unanswered] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineWays.Controls
