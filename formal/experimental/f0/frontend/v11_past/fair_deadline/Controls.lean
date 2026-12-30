import DeadlinePrefix
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! Hand-written shapes from ci/language_pairs/first/deadline.spock.
Atoms name states by equality. No source reader is involved. -/

namespace F0.V11.DeadlineControls

set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

def initial : V := .int 0
def middle : V := .int 1
def goal : V := .int 2
def waiting : V := .int 3

def direct : Act := .ret (.lit goal)
def detour : Act := .ite (.op .eq [.var 0, .lit initial]) (.ret (.lit middle)) direct
def advance : Clause := ⟨false, 0⟩

def model (start : V) (step duty : Act) : TemporalContext :=
  let b : Program := ⟨.full, ⟨[], [step], []⟩, 0, [], .int, false, false, none, [start]⟩
  let f : Fairness := ⟨⟨[], [duty], []⟩, [advance]⟩
  ⟨⟨⟨⟨b, []⟩, b, none, []⟩, [], []⟩, f, [], []⟩

def fast := model initial direct direct
def slow := model initial detour detour
def quick : Timed V := .within 1 (.atom initial) (.atom goal)
def parked : Nat → V := fun _ => goal

theorem parks_fair {c : TemporalContext} {σ : Nat → V}
    (clauses : c.fairness.clauses = [advance]) (off : c.fairness.Disabled advance goal)
    (d : Nat) (parks : ∀ i, σ (i + d) = goal) : c.fairness.Fair σ := by
  intro a ha
  rw [clauses] at ha
  have eq := List.mem_singleton.mp ha
  subst a
  left
  change ∀ n, ∃ m, n ≤ m ∧ c.fairness.Disabled advance (σ m)
  intro n
  refine ⟨n + d, Nat.le_add_right n d, ?_⟩
  rw [parks]
  exact off

theorem parks_progress {b : Program} {σ : Nat → V} (edges : b.edges goal = [goal])
    (d : Nat) (parks : ∀ i, σ (i + d) = goal) : b.Progresses σ := by
  intro n
  refine ⟨n + d, Nat.le_add_right n d, Or.inr ?_⟩
  rw [parks, edges]
  exact fun _ h => List.mem_singleton.mp h

def fastRun : Nat → V
  | 0 | 1 => initial
  | _ + 2 => goal

/-- Two positions elapse from the first trigger, but the goal is exactly on budget.
The repeated trigger at position one must also be answered. -/
theorem direct_on_time :
    fast.base.Behaves fastRun ∧ fast.fairness.Fair fastRun ∧ quick.About fast.base fastRun ∧
    changed fastRun 0 1 = 0 ∧ changed fastRun 0 2 = 1 ∧ quick.Sat Eq fastRun := by
  refine ⟨⟨List.mem_cons_self, ?_⟩,
    parks_fair (c := fast) (σ := fastRun) rfl (by unfold Fairness.Disabled; decide +kernel) 2 (fun _ => rfl),
    parks_progress (b := fast.base) (σ := fastRun) (by decide +kernel) 2 (fun _ => rfl),
    rfl, rfl, ?_⟩
  · intro i
    match i with
    | 0 => exact Or.inl rfl
    | 1 => exact Or.inr (show goal ∈ fast.base.edges initial from by decide +kernel)
    | _ + 2 => exact Or.inl rfl
  · intro t hit
    change initial = fastRun t at hit
    match t with
    | 0 => exact ⟨2, by decide +kernel, rfl⟩
    | 1 => exact ⟨1, by decide +kernel, rfl⟩
    | _ + 2 => exact False.elim ((by decide : initial ≠ goal) hit)

/-- A goal true at the trigger needs no change at all. -/
theorem immediate (σ : Nat → V) :
    (Timed.within 0 (.atom initial) (.atom initial)).Sat Eq σ := by
  intro t hit
  exact ⟨0, Nat.le_refl 0, hit⟩

def slowRun : Nat → V
  | 0 => initial
  | 1 => middle
  | _ + 2 => goal

/-- The goal is present on the cut itself, one change too late. -/
theorem detour_late :
    slowRun 2 = goal ∧ changed slowRun 0 2 = 2 ∧
    slow.base.Behaves (splice slowRun parked 2) ∧ slow.fairness.Fair (splice slowRun parked 2) ∧
    quick.About slow.base (splice slowRun parked 2) ∧ ¬ quick.Sat Eq (splice slowRun parked 2) := by
  refine ⟨rfl, rfl, TemporalContext.splice_deadline (c := slow) (P := Eq)
    (p := .atom initial) (q := .atom goal) (σ := slowRun) (τ := parked) (t := 0) (n := 2) (k := 1)
    List.mem_cons_self ?_ rfl rfl (by decide) rfl ?_ (by decide +kernel) rfl
    (fun _ => Or.inl rfl)
    (parks_fair (c := slow) (σ := parked) rfl (by unfold Fairness.Disabled; decide +kernel) 0 (fun _ => rfl))
    (parks_progress (b := slow.base) (σ := parked) (by decide +kernel) 0 (fun _ => rfl))⟩
  · intro i hi
    match i with
    | 0 => exact Or.inr (show middle ∈ slow.base.edges initial from by decide +kernel)
    | 1 => exact Or.inr (show goal ∈ slow.base.edges middle from by decide +kernel)
    | _ + 2 => omega
  · intro i _ few
    have lt : i < 2 := by
      exact Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge few
        (changed_over_budget (σ := slowRun) (t := 0) (i := 2) (k := 1) (by decide +kernel) h)
    change goal ≠ slowRun (0 + i)
    rcases show i = 0 ∨ i = 1 by omega with rfl | rfl <;> decide +kernel

def delayedStep : Act := .ite (.op .eq [.var 0, .lit waiting]) (.ret (.lit initial)) detour
def delayed := model waiting delayedStep delayedStep
def delayedRun : Nat → V
  | 0 => waiting
  | 1 => initial
  | 2 | 3 => middle
  | _ + 4 => goal

/-- The first change precedes the trigger. The stutter after it is free.
Only the changes 0 → 1 and 1 → 2 count against this trigger. -/
theorem later_trigger :
    delayedRun 0 ≠ initial ∧ delayedRun 1 = initial ∧ changed delayedRun 1 2 = 1 ∧
    changed delayedRun 1 3 = 2 ∧ delayed.base.Behaves (splice delayedRun parked 4) ∧
    delayed.fairness.Fair (splice delayedRun parked 4) ∧ quick.About delayed.base (splice delayedRun parked 4) ∧
    ¬ quick.Sat Eq (splice delayedRun parked 4) := by
  refine ⟨by decide, rfl, rfl, rfl, TemporalContext.splice_deadline (c := delayed) (P := Eq)
    (p := .atom initial) (q := .atom goal) (σ := delayedRun) (τ := parked) (t := 1) (n := 4) (k := 1)
    List.mem_cons_self ?_ rfl rfl (by decide) rfl ?_ (by decide +kernel) rfl
    (fun _ => Or.inl rfl)
    (parks_fair (c := delayed) (σ := parked) rfl (by unfold Fairness.Disabled; decide +kernel) 0 (fun _ => rfl))
    (parks_progress (b := delayed.base) (σ := parked) (by decide +kernel) 0 (fun _ => rfl))⟩
  · intro i hi
    match i with
    | 0 => exact Or.inr (show initial ∈ delayed.base.edges waiting from by decide +kernel)
    | 1 => exact Or.inr (show middle ∈ delayed.base.edges initial from by decide +kernel)
    | 2 => exact Or.inl rfl
    | 3 => exact Or.inr (show goal ∈ delayed.base.edges middle from by decide +kernel)
    | _ + 4 => omega
  · intro i _ few
    have lt : i < 3 := by
      exact Nat.lt_of_not_ge fun h => Nat.not_lt_of_ge few
        (changed_over_budget (σ := delayedRun) (t := 1) (i := 3) (k := 1) (by decide +kernel) h)
    change goal ≠ delayedRun (1 + i)
    rcases show i = 0 ∨ i = 1 ∨ i = 2 by omega with rfl | rfl | rfl <;> decide +kernel

/-- A legal fair progressing suffix at the wrong state cannot be attached. -/
theorem wrong_join :
    slow.base.Runs parked ∧ slow.fairness.Fair parked ∧ slow.base.Progresses parked ∧
    parked 0 ≠ slowRun 1 :=
  ⟨fun _ => Or.inl rfl,
   parks_fair (c := slow) (σ := parked) rfl (by unfold Fairness.Disabled; decide +kernel) 0 (fun _ => rfl),
   parks_progress (b := slow.base) (σ := parked) (by decide +kernel) 0 (fun _ => rfl), by decide⟩

/-- The weak duty is disabled at the goal, but the program can still change state. -/
def idle := model goal (.ret (.lit middle)) direct

theorem fair_idle :
    idle.base.Runs parked ∧ idle.fairness.Fair parked ∧ middle ∈ idle.base.edges goal ∧
    ¬ idle.base.Progresses parked := by
  have edge : middle ∈ idle.base.edges goal := by decide +kernel
  refine ⟨fun _ => Or.inl rfl,
    parks_fair (c := idle) (σ := parked) rfl (by unfold Fairness.Disabled; decide +kernel) 0 (fun _ => rfl),
    edge, ?_⟩
  intro progress
  obtain ⟨_, _, moves | dead⟩ := progress 0
  · exact moves rfl
  · exact (by decide : middle ≠ goal) (dead middle edge)

/-- Here only self steps are legal, while the weak duty always demands a change. -/
def trap := model goal direct (.ret (.lit middle))

theorem trapped :
    trap.base.Runs parked ∧ trap.base.Progresses parked ∧ ¬ trap.Continues goal := by
  have edges : trap.base.edges goal = [goal] := by decide +kernel
  refine ⟨fun _ => Or.inl rfl, parks_progress (σ := parked) edges 0 (fun _ => rfl), ?_⟩
  rintro ⟨τ, start, runs, fair⟩
  have fixed : ∀ i, τ i = goal := by
    intro i
    induction i with
    | zero => exact start
    | succ i ih =>
      rcases runs i with same | edge
      · exact same.trans ih
      · rw [ih, edges] at edge
        exact List.mem_singleton.mp edge
  have enabled : trap.fairness.changes advance goal = .ok [middle] := by decide +kernel
  rcases fair advance List.mem_cons_self with off | taken
  · change ∀ n, ∃ m, n ≤ m ∧ trap.fairness.Disabled advance (τ m) at off
    obtain ⟨m, _, disabled⟩ := off 0
    unfold Fairness.Disabled at disabled
    rw [fixed, enabled] at disabled
    cases disabled
  · obtain ⟨m, _, ws, got, member⟩ := taken 0
    rw [fixed, enabled] at got
    cases got
    rw [fixed] at member
    exact (by decide : goal ∉ [middle]) member

open Lean in
run_cmd do
  for root in [``changed_splice_prefix, ``changed_over_budget, ``Program.Progresses.splice,
      ``splice_miss_at, ``TemporalContext.splice_deadline, ``parks_fair, ``parks_progress,
      ``direct_on_time, ``immediate, ``detour_late, ``later_trigger, ``wrong_join,
      ``fair_idle, ``trapped] do
    let axs ← collectAxioms root
    for ax in axs do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {root}"
    logInfo m!"AXIOMS {root} {axs.toList}"

end F0.V11.DeadlineControls
