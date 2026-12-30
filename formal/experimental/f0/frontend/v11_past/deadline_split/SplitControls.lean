import DeadlineSplit
import Lean.Elab.Command
import Lean.Util.CollectAxioms

namespace F0.V11.DeadlineSplit.Controls

set_option Elab.async false
set_option maxRecDepth 65536

def start : V := .int 0
def middle : V := .int 1
def finish : V := .int 2
def missing : V := .int 3

/-- At finish, even the program's explicit step is a self-loop. -/
def model : Program :=
  let step : Act := .ite (.op .eq [.var 0, .lit start]) (.ret (.lit middle)) (.ret (.lit finish))
  ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, [start]⟩

def advance : Clause := ⟨false, 0⟩

def fairness : Fairness :=
  let step : Act := .require (.op .eq [.var 0, .lit middle]) (.ret (.lit finish))
  ⟨⟨[], [step], []⟩, [advance]⟩

/-- Trigger at time 1, stutter once more, change twice, then park. -/
def path : Nat → V
  | 0 | 1 | 2 => start
  | 3 => middle
  | _ + 4 => finish

theorem legal : model.Behaves path := by
  refine ⟨List.mem_cons_self, ?_⟩
  intro n
  match n with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inl rfl
  | 2 => exact Or.inr (show middle ∈ model.edges start from by decide +kernel)
  | 3 => exact Or.inr (show finish ∈ model.edges middle from by decide +kernel)
  | _ + 4 => exact Or.inl rfl

theorem fair : fairness.Fair path := by
  intro a ha
  change a ∈ [advance] at ha
  have eq := List.mem_singleton.mp ha
  subst a
  left
  change ∀ n, ∃ m, n ≤ m ∧ fairness.Disabled advance (path m)
  intro n
  refine ⟨n + 4, Nat.le_add_right n 4, ?_⟩
  change fairness.changes advance finish = .ok []
  decide +kernel

theorem progress : model.Progresses path := by
  intro n
  refine ⟨n + 4, Nat.le_add_right n 4, .inr ?_⟩
  change ∀ w ∈ model.edges finish, w = finish
  rw [show model.edges finish = [finish] by decide +kernel]
  exact fun _ h => List.mem_singleton.mp h

theorem immediate : (Timed.within 0 (.atom start) (.atom start)).Sat Eq path := by
  intro t trigger
  exact ⟨0, Nat.le_refl 0, trigger⟩

/-- A later zero-cost witness is valid, but cannot be the first occurrence
of a state-local goal if it was absent at the trigger. -/
theorem delayed :
    changed path 1 1 = 0 ∧ (Form.atom start).Sat Eq path (1 + 1) ∧
    ∀ (q : Form V) (j : Nat), q.still = true → changed path 1 j = 0 →
      q.Sat Eq path (1 + j) → q.Sat Eq path 1 := by
  refine ⟨by decide, rfl, ?_⟩
  intro q j still zero
  exact (Form.sat_still (P := Eq) (zero_changes zero) still).mp

theorem on_budget :
    changed path 1 2 = 1 ∧ (Form.atom middle).Sat Eq path (1 + 2) ∧
    ((Form.atom start).Sat Eq path 1 →
      ∃ j, changed path 1 j ≤ 1 ∧ (Form.atom middle).Sat Eq path (1 + j)) :=
  ⟨by decide, rfl, fun _ => ⟨2, by decide, rfl⟩⟩

/-- The goal at the crossing itself is too late. The strict prefix includes
time 1, its stutter, and the state reached on change one. -/
theorem one_late :
    changed path 1 3 = 2 ∧ (Form.atom finish).Sat Eq path (1 + 3) ∧
    Crossing Eq path 1 1 (.atom finish) 3 ∧
    ¬ (Timed.within 1 (.atom start) (.atom finish)).Sat Eq path := by
  have cut : Crossing Eq path 1 1 (.atom finish) 3 := by
    refine ⟨by decide, ?_⟩
    intro j lt
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    change changed path 1 j ≤ 1 ∧ finish ≠ path (1 + j)
    rcases cases' with rfl | rfl | rfl <;> decide
  refine ⟨by decide, rfl, cut, ?_⟩
  intro sat
  exact (miss_iff (P := Eq) (p := .atom start) (q := .atom finish) (t := 1) (k := 1)
    legal fair progress rfl).mpr ⟨rfl, 3, .inl cut, suffix legal.2 fair progress 4⟩ (sat 1)

/-- With budget three the run stops one change short. Even an unbounded
search for a crossing would miss this violation. -/
theorem terminal_miss :
    (∀ j, changed path 1 j < 3) ∧
    (¬ ∃ i, Crossing Eq path 1 3 (.atom missing) i) ∧
    (∃ i, Parked model Eq path 1 3 (.atom missing) i) ∧
    ¬ (Timed.within 3 (.atom start) (.atom missing)).Sat Eq path := by
  have below (j : Nat) : changed path 1 j < 3 := by
    by_cases early : j ≤ 3
    · exact Nat.lt_of_le_of_lt (changed_mono (σ := path) (n := 1) early) (by decide : changed path 1 3 < 3)
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show 3 ≤ j by omega)
    have rest : changed path (1 + 3) d = 0 := by
      apply changed_still
      intro m _
      exact (congrArg path (Nat.add_comm (1 + 3) m)).trans rfl
    rw [changed_split, rest, Nat.add_zero]
    decide
  have never (n : Nat) : missing ≠ path n := by
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | 3 => decide
    | _ + 4 => exact (by decide : missing ≠ finish)
  have noCut : ¬ ∃ i, Crossing Eq path 1 3 (.atom missing) i :=
    fun ⟨i, cut⟩ => Nat.not_lt_of_ge (Nat.le_of_lt (below i)) cut.1
  have miss : ¬ ((Form.atom start).Sat Eq path 1 →
      ∃ j, changed path 1 j ≤ 3 ∧ (Form.atom missing).Sat Eq path (1 + j)) := by
    intro response
    obtain ⟨j, _, hit⟩ := response rfl
    exact never (1 + j) hit
  obtain ⟨_, i, witness, _⟩ := (miss_iff (P := Eq) (p := .atom start) (q := .atom missing)
    (t := 1) (k := 3) legal fair progress rfl).mp miss
  exact ⟨below, noCut, ⟨i, witness.resolve_left fun cut => noCut ⟨i, cut⟩⟩, fun sat => miss (sat 1)⟩

/-- Weak fairness alone permits idle at start. The program can still change. -/
theorem enabled_idle :
    model.Behaves (fun _ => start) ∧ fairness.Fair (fun _ => start) ∧
    ¬ model.Progresses (fun _ => start) := by
  refine ⟨⟨List.mem_cons_self, fun _ => .inl rfl⟩, ?_, ?_⟩
  · intro a ha
    change a ∈ [advance] at ha
    have eq := List.mem_singleton.mp ha
    subst a
    left
    change ∀ n : Nat, ∃ m, n ≤ m ∧ fairness.Disabled advance start
    intro n
    refine ⟨n, Nat.le_refl n, ?_⟩
    unfold Fairness.Disabled
    decide +kernel
  · intro goes
    obtain ⟨_, _, step | dead⟩ := goes 0
    · exact step rfl
    · have edge : middle ∈ model.edges start := by decide +kernel
      exact (by decide : middle ≠ start) (dead middle edge)

open Lean in
run_cmd do
  for root in [``Crossing, ``Parked, ``suffix, ``first_crossing, ``maximum_count, ``zero_changes,
      ``terminal_of_max, ``terminal_persists, ``miss_iff, ``legal, ``fair, ``progress, ``immediate,
      ``delayed, ``on_budget, ``one_late, ``terminal_miss, ``enabled_idle] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineSplit.Controls
