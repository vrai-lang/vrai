import FairDeadlineStatementV11
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Hand-built evaluator inputs for the semantic statement only. -/

namespace FairDeadlineStatementV11.Controls
open F0.V11

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

def initial : V := .int 0
def goal : V := .int 1
def other : V := .int 2
def finish : Act := .ret (.lit goal)
def back : Act := .ret (.lit initial)
def atState (v : V) : Core := .op .eq [.var 0, .lit v]
def yes : Core := .lit (.bool true)
def never : Core := .lit (.bool false)
def weak : Clause := ⟨false, 0⟩

def program (step : Act) (starts : List V) : Program :=
  ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, starts⟩

def machine := program finish [initial]

def fixture (b : Program) (k : Nat) (q : Core) (duty : Act) : Input :=
  let c : TemporalContext := ⟨⟨⟨⟨b, []⟩, b, none, []⟩, [], []⟩, .none, [], []⟩
  let e : Expansion := ⟨⟨[], [duty], []⟩, 0, [⟨1, 0⟩], [⟨⟨1, 0⟩, false, [], []⟩]⟩
  ⟨c, e, ⟨0, 0⟩, "deadline", ⟨[yes, q], [], []⟩, k, 0, 1⟩

def direct (k : Nat) (q : Core) := fixture machine k q finish
def onBudget := direct 1 (atState goal)
def late := direct 0 (atState goal)
def now := direct 0 yes
def neverGoal := direct 1 never

theorem edges (v : V) : machine.edges v = [goal] := by rfl

theorem reachable {v} (h : Reached machine v) : v = initial ∨ v = goal := by
  cases h with
  | start h => exact Or.inl (List.mem_singleton.mp h)
  | step _ h =>
    rw [edges] at h
    exact Or.inr (List.mem_singleton.mp h)

theorem checked (k : Nat) (q : Core)
    (first : ∃ a, (direct k q).property.truth 1 initial = .ok a)
    (last : ∃ a, (direct k q).property.truth 1 goal = .ok a) : Checked (direct k q) := by
  refine ⟨rfl, List.cons_ne_nil _ _, List.cons_ne_nil _ _, rfl, ?_, ?_⟩
  · apply (RefineContext.safe_nil (c := (direct k q).context.refined) rfl).mpr
    apply (StepContext.safe_nil (s := (direct k q).context.refined.steps) rfl).mpr
    change machine.Safe
    intro v _
    rfl
  · intro v hv
    constructor
    · intro i hi
      change i ∈ [0, 1] at hi
      rcases List.mem_cons.mp hi with h | h
      · subst i
        exact ⟨true, rfl⟩
      · obtain rfl := List.mem_singleton.mp h
        rcases reachable hv with rfl | rfl
        · exact first
        · exact last
    · intro a ha
      change a ∈ [weak] at ha
      obtain rfl := List.mem_singleton.mp ha
      change ∃ ws, onBudget.context.fairness.changes weak v = .ok ws
      rcases reachable hv with rfl | rfl
      · exact ⟨[goal], by decide +kernel⟩
      · exact ⟨[], by decide +kernel⟩

/-- Terminal progress and weak fairness on the same suffix. -/
theorem settles {σ : Nat → V} (d : Nat) (tail : ∀ i, σ (i + d) = goal) :
    onBudget.context.fairness.Fair σ ∧ machine.Progresses σ := by
  constructor
  · intro a ha
    change a ∈ [weak] at ha
    obtain rfl := List.mem_singleton.mp ha
    left
    change ∀ n, ∃ m, n ≤ m ∧ onBudget.context.fairness.Disabled weak (σ m)
    intro n
    refine ⟨n + d, Nat.le_add_right n d, ?_⟩
    rw [tail]
    unfold Fairness.Disabled
    decide +kernel
  · intro n
    refine ⟨n + d, Nat.le_add_right n d, Or.inr ?_⟩
    rw [tail, edges]
    exact fun _ h => List.mem_singleton.mp h

theorem continuation (v : V) : Continues onBudget.context v := by
  let σ : Nat → V := fun | 0 => v | _ + 1 => goal
  have joint := settles (σ := σ) 1 (fun _ => rfl)
  refine ⟨σ, rfl, ?_, joint.1, joint.2⟩
  intro i
  right
  change goal ∈ machine.edges (σ i)
  rw [edges]
  exact List.mem_cons_self

/-- Holds.sat includes offset zero. Both slots evaluate to true even at
the initial state, before any change. -/
theorem immediate : Verdict now .holds := by
  change Holds now
  refine ⟨checked 0 yes ⟨true, rfl⟩ ⟨true, rfl⟩, fun v _ => continuation v, ?_⟩
  intro σ _ _ _ t _
  exact ⟨0, Nat.le_refl 0, rfl⟩

/-- Holds.sat includes change k. Until the first response, a run has
only stuttered. Staying there forever contradicts progress. -/
theorem on_time : Verdict onBudget .holds := by
  change Holds onBudget
  refine ⟨checked 1 (atState goal) ⟨false, by decide +kernel⟩ ⟨true, by decide +kernel⟩,
    fun v _ => continuation v, ?_⟩
  intro σ legal _ progress t _
  have hit : onBudget.property.truth 1 goal = .ok true := by decide +kernel
  change ∃ i, changed σ t i ≤ 1 ∧ onBudget.property.truth 1 (σ (t + i)) = .ok true
  apply Classical.byContradiction
  intro miss
  have wait : ∀ i, changed σ t i = 0 ∧ σ (t + i) ≠ goal := by
    intro i
    induction i with
    | zero =>
      exact ⟨rfl, fun e => miss ⟨0, Nat.zero_le _, (congrArg (onBudget.property.truth 1) e).trans hit⟩⟩
    | succ i ih =>
      rcases legal.2 (t + i) with stay | step
      · exact ⟨(changed_stutter (σ := σ) (n := t) (i := i) stay).trans ih.1, fun e => ih.2 (stay.symm.trans e)⟩
      · change σ (t + i + 1) ∈ machine.edges (σ (t + i)) at step
        rw [edges] at step
        have e := List.mem_singleton.mp step
        have diff : σ (t + i + 1) ≠ σ (t + i) := fun h => ih.2 (h.symm.trans e)
        have few : changed σ t (i + 1) ≤ 1 := by
          exact Nat.le_of_eq ((changed_change (σ := σ) (n := t) (i := i) diff).trans (congrArg Nat.succ ih.1))
        exact False.elim (miss ⟨i + 1, few, (congrArg (onBudget.property.truth 1) e).trans hit⟩)
  obtain ⟨m, le, event⟩ := progress t
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le le
  have edge : goal ∈ machine.edges (σ (t + i)) := by rw [edges]; exact List.mem_cons_self
  rcases event with diff | dead
  · rcases legal.2 (t + i) with stay | step
    · exact diff stay
    · change σ (t + i + 1) ∈ machine.edges (σ (t + i)) at step
      rw [edges] at step
      exact (wait (i + 1)).2 (List.mem_singleton.mp step)
  · exact (wait i).2 (dead goal edge).symm

def path : Loop V := ⟨[initial, initial], goal, []⟩
def history := [initial, initial, goal]

theorem tail_goal (n : Nat) : path.run (n + 2) = goal := by
  simp [path, Loop.run, Loop.after]

theorem legal_path : machine.Behaves path.run := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro i
  cases i with
  | zero => exact Or.inl rfl
  | succ n =>
    right
    change path.run (n + 2) ∈ machine.edges (path.run (n + 1))
    rw [edges, tail_goal]
    exact List.mem_cons_self

/-- Refutes.absent permits a goal at k+1. The repeat costs nothing and
both positions before the change must be goal-free. -/
theorem crossing : Verdict late (.refuted history 0 2 path) := by
  have ok := checked 0 (atState goal) ⟨false, by decide +kernel⟩ ⟨true, by decide +kernel⟩
  have joint := settles 2 tail_goal
  change Refutes late history 0 2 path
  refine ⟨ok, rfl, legal_path, fun _ => rfl, rfl,
    fun _ => StepContext.judge_nil (s := late.context.refined.steps) rfl _,
    fun _ => rfl, fun i => ok.answers _ (legal_path.reached i), joint.1, joint.2, rfl, ?_, ?_⟩
  · intro i few
    match i with
    | 0 => decide +kernel
    | 1 => decide +kernel
    | n + 2 =>
      have count (m : Nat) : changed path.run 0 (m + 2) = 1 := by
        induction m with
        | zero => rfl
        | succ m ih =>
          have same : path.run (0 + (m + 2) + 1) = path.run (0 + (m + 2)) := by
            rw [Nat.zero_add, tail_goal m]
            exact tail_goal (m + 1)
          exact (changed_stutter (σ := path.run) (n := 0) (i := m + 2) same).trans ih
      rw [count n] at few
      exact False.elim ((by decide : ¬ 1 ≤ 0) few)
  · left
    refine ⟨by decide +kernel, ?_⟩
    intro i lt
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> decide +kernel

/-- Refutes.exactTrace rejects a dropped repeat and a reordered history
even with the same legal continuation and cut. -/
theorem exact_history :
    ¬ Verdict late (.refuted [initial, goal] 0 2 path) ∧
    ¬ Verdict late (.refuted [initial, goal, initial] 0 2 path) := by
  constructor
  · intro h
    change Refutes late _ _ _ _ at h
    exact (by decide : [initial, goal] ≠ (List.range 3).map path.run) h.exactTrace
  · intro h
    change Refutes late _ _ _ _ at h
    exact (by decide : [initial, goal, initial] ≠ (List.range 3).map path.run) h.exactTrace

/-- Endpoint accepts true parking and rejects both premature parking at
an enabled idle and a cut after the first crossing. -/
theorem endpoints :
    Verdict neverGoal (.refuted history 1 1 path) ∧
    ¬ Verdict neverGoal (.refuted [initial, initial] 0 1 path) ∧
    ¬ Verdict late (.refuted (history ++ [goal]) 0 3 path) := by
  have ok := checked 1 never ⟨false, rfl⟩ ⟨false, rfl⟩
  have joint := settles 2 tail_goal
  refine ⟨?_, ?_, ?_⟩
  · change Refutes neverGoal history 1 1 path
    refine ⟨ok, rfl, legal_path, fun _ => rfl, rfl,
      fun _ => StepContext.judge_nil (s := neverGoal.context.refined.steps) rfl _,
      fun _ => rfl, fun i => ok.answers _ (legal_path.reached i), joint.1, joint.2, rfl, ?_, ?_⟩
    · intro _ _
      exact (by decide : (SourceSem.Res.ok false) ≠ .ok true)
    · right
      refine ⟨by decide +kernel, ?_⟩
      rw [show neverGoal.context.base.edges (path.run (1 + 1)) = [goal] from edges _]
      exact fun _ h => List.mem_singleton.mp h
  · intro h
    change Refutes neverGoal _ _ _ _ at h
    rcases h.endpoint with over | parked
    · exact (by decide +kernel : ¬ 1 < changed path.run 0 1) over.1
    · have edge : goal ∈ machine.edges (path.run 1) := by rw [edges]; exact List.mem_cons_self
      exact (by decide : goal ≠ initial) (parked.2 goal edge)
  · intro h
    change Refutes late _ _ _ _ at h
    rcases h.endpoint with over | parked
    · exact (by decide +kernel : ¬ changed path.run 0 2 ≤ 0) (over.2 2 (by decide))
    · exact (by decide +kernel : ¬ changed path.run 0 3 ≤ 0) parked.1

/-- Refutes.absent includes the trigger itself and the last in-budget
change. Neither an immediate goal nor a goal at k can be called a miss. -/
theorem in_budget :
    ¬ Verdict now (.refuted history 0 2 path) ∧
    ¬ Verdict onBudget (.refuted history 0 2 path) := by
  constructor
  · intro h
    change Refutes now _ _ _ _ at h
    exact h.absent 0 (Nat.le_refl 0) rfl
  · intro h
    change Refutes onBudget _ _ _ _ at h
    exact h.absent 2 (by decide +kernel) (by decide +kernel)

/-- A weak duty demanding a return from the terminal state can never
be kept on a run parked there. -/
theorem unfair_tail {f : Fairness} {σ : Nat → V} (d : Nat)
    (tail : ∀ i, d ≤ i → σ i = goal) (member : weak ∈ f.clauses)
    (enabled : f.changes weak goal = .ok [initial]) : ¬ f.Fair σ := by
  intro fair
  rcases fair weak member with off | taken
  · change ∀ n, ∃ m, n ≤ m ∧ f.Disabled weak (σ m) at off
    obtain ⟨m, le, disabled⟩ := off d
    unfold Fairness.Disabled at disabled
    rw [tail m le, enabled] at disabled
    cases disabled
  · obtain ⟨m, le, ws, got, hit⟩ := taken d
    rw [tail m le, enabled] at got
    cases got
    rw [tail (m + 1) (Nat.le_trans le (Nat.le_succ _))] at hit
    exact (by decide : goal ∉ [initial]) hit

def idle : Nat → V := fun _ => initial
def trapped := fixture machine 0 yes back

/-- Continues must supply one run. Idling keeps the duty but cannot
progress. Every progressing run reaches the terminal trap, including
the displayed legal path. Holds.closed rejects even a trivial deadline. -/
theorem separate_loops :
    machine.Behaves idle ∧ trapped.context.fairness.Fair idle ∧ ¬ machine.Progresses idle ∧
    machine.Behaves path.run ∧ machine.Progresses path.run ∧
    ¬ trapped.context.fairness.Fair path.run ∧ ¬ Verdict trapped .holds := by
  have impossible : ∀ σ, machine.Runs σ → machine.Progresses σ →
      ¬ trapped.context.fairness.Fair σ := by
    intro σ runs goes
    obtain ⟨m, _, event⟩ := goes 0
    have reached : σ (m + 1) = goal := by
      rcases runs m with stay | step
      · rcases event with diff | dead
        · exact False.elim (diff stay)
        · have edge : goal ∈ machine.edges (σ m) := by rw [edges]; exact List.mem_cons_self
          exact stay.trans (dead goal edge).symm
      · rw [edges] at step
        exact List.mem_singleton.mp step
    have fixed (j : Nat) : σ (m + 1 + j) = goal := by
      induction j with
      | zero => exact reached
      | succ j ih =>
        rcases runs (m + 1 + j) with stay | step
        · exact stay.trans ih
        · rw [edges] at step
          exact List.mem_singleton.mp step
    refine unfair_tail (σ := σ) (f := trapped.context.fairness) (m + 1) ?_
      List.mem_cons_self (by decide +kernel)
    intro i le
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
    exact fixed j
  have goes := (settles 2 tail_goal).2
  refine ⟨⟨List.mem_cons_self, fun _ => Or.inl rfl⟩, ?_, ?_, legal_path, goes,
    impossible _ legal_path.2 goes, ?_⟩
  · intro a ha
    change a ∈ [weak] at ha
    obtain rfl := List.mem_singleton.mp ha
    left
    change ∀ n, ∃ m, n ≤ m ∧ trapped.context.fairness.Disabled weak initial
    exact fun n => ⟨n, Nat.le_refl _, by unfold Fairness.Disabled; decide +kernel⟩
  · intro progress
    obtain ⟨m, _, diff | dead⟩ := progress 0
    · exact diff rfl
    · have edge : goal ∈ machine.edges initial := by rw [edges]; exact List.mem_cons_self
      exact (by decide : goal ≠ initial) (dead goal edge)
  · intro h
    change Holds trapped at h
    obtain ⟨σ, _, runs, fair, progress⟩ := h.closed initial (.start List.mem_cons_self)
    exact impossible σ runs progress fair

/-- Refutes.behaves checks the edge *after* this exact history. The
closing edge from the terminal goal back to the initial state is illegal. -/
theorem illegal_close :
    ¬ Verdict late (.refuted history 0 2 ⟨[initial], initial, [goal]⟩) := by
  intro h
  change Refutes late _ _ _ _ at h
  have move : machine.Moves goal initial := h.behaves.2 2
  rcases move with same | step
  · exact (by decide : initial ≠ goal) same
  · rw [edges] at step
    exact (by decide : initial ∉ [goal]) step

def stem := fixture machine 0 (atState goal) (.ite (atState initial) finish back)

/-- Refutes.fair uses expanded duties on the full run. The actual take
from the stem cannot discharge the recurrent duty on the closing pair. -/
theorem stem_only :
    stem.context.fairness.Takes weak (path.run 1) (path.run 2) ∧
    ¬ Verdict stem (.refuted history 0 2 path) := by
  refine ⟨⟨[goal], by decide +kernel, List.mem_cons_self⟩, ?_⟩
  intro h
  change Refutes stem _ _ _ _ at h
  refine unfair_tail (σ := path.run) (f := stem.context.fairness) 2 ?_ List.mem_cons_self
    (by decide +kernel) h.fair
  intro i le
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Nat.add_comm]
  exact tail_goal j

/-- Checked.starts blocks vacuous truth even when there is no reachable
state at which the continuation obligation could fail. -/
theorem empty_starts : ¬ Verdict (fixture (program finish []) 0 yes finish) .holds := by
  intro h
  change Holds _ at h
  exact h.checked.starts rfl

def fork := program (.ite (atState initial) (.arms [finish, .ret (.lit other)]) finish) [initial]
def faulty := fixture fork 0 (.ite (atState other) (.op .head [.list []]) (atState goal)) finish

/-- Checked.answers covers every reachable branch on both signs. The
response is defined throughout the displayed run but faults on another exit. -/
theorem off_prefix :
    (∀ i, ∃ b, faulty.property.truth 1 (path.run i) = .ok b) ∧
    Reached fork other ∧ faulty.property.truth 1 other = .fault ∧
    ¬ Verdict faulty .holds ∧ ¬ Verdict faulty (.refuted history 0 2 path) := by
  have branch : Reached fork other :=
    .step (v := initial) (.start List.mem_cons_self) (by decide +kernel)
  have fault : faulty.property.truth 1 other = .fault := by decide +kernel
  have rejected : ¬ Checked faulty := by
    intro ok
    obtain ⟨b, answer⟩ := (ok.answers other branch).1 1 (by decide +kernel)
    rw [fault] at answer
    cases answer
  refine ⟨?_, branch, fault, ?_, ?_⟩
  · intro i
    match i with
    | 0 => exact ⟨false, by decide +kernel⟩
    | 1 => exact ⟨false, by decide +kernel⟩
    | n + 2 =>
      rw [tail_goal]
      exact ⟨true, by decide +kernel⟩
  · intro h
    change Holds faulty at h
    exact rejected h.checked
  · intro h
    change Refutes faulty _ _ _ _ at h
    exact rejected h.checked

open Lean in
run_cmd do
  for root in [``FairDeadlineStatementV11.exclusive, ``FairDeadlineStatementV11.Refutes.length, ``edges, ``reachable, ``checked, ``settles,
      ``continuation, ``immediate, ``on_time, ``tail_goal, ``legal_path, ``crossing,
      ``exact_history, ``endpoints, ``in_budget, ``unfair_tail, ``separate_loops,
      ``illegal_close, ``stem_only, ``empty_starts, ``off_prefix] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end FairDeadlineStatementV11.Controls
