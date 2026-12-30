import V11PastCert

/-!
# Two ways to miss a deadline at a given trigger

A crossing excludes the goal strictly before the cut. Parking excludes it at the
cut too. In both cases the continuation is part of the given infinite behavior.
This is an internal characterization, with no finiteness or periodicity premise.
-/

namespace F0.V11.DeadlineSplit

variable {α : Type} {P : α → V → Prop} {σ : Nat → V} {t k i : Nat}
  {b : Program} {f : Fairness} {p q : Form α}

def Crossing (P : α → V → Prop) (σ : Nat → V) (t k : Nat) (q : Form α) (i : Nat) : Prop :=
  k < changed σ t i ∧
    ∀ j, j < i → changed σ t j ≤ k ∧ ¬ q.Sat P σ (t + j)

def Parked (b : Program) (P : α → V → Prop) (σ : Nat → V) (t k : Nat) (q : Form α) (i : Nat) : Prop :=
  (∀ j, changed σ t j ≤ k) ∧
    (∀ w ∈ b.edges (σ (t + i)), w = σ (t + i)) ∧
    ∀ j, j ≤ i → ¬ q.Sat P σ (t + j)

/-- The cut need not be a start state. Its actual suffix still takes legal steps. -/
theorem suffix (runs : b.Runs σ) (fair : f.Fair σ) (progress : b.Progresses σ) (s : Nat) :
    b.Runs (fun j => σ (s + j)) ∧ f.Fair (fun j => σ (s + j)) ∧
    b.Progresses (fun j => σ (s + j)) := by
  refine ⟨fun j => runs (s + j),
    (Fairness.fair_shift (σ := σ) (τ := fun j => σ (s + j)) (n := s) fun _ => rfl).mp fair, ?_⟩
  intro n
  obtain ⟨m, le, event⟩ := progress (s + n)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show s ≤ m by omega)
  exact ⟨d, by omega, event⟩

theorem first_crossing (over : ∃ j, k < changed σ t j) :
    ∃ i, k < changed σ t i ∧ ∀ j, j < i → changed σ t j ≤ k := by
  obtain ⟨n, hn⟩ := over
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases earlier : ∃ j, j < n ∧ k < changed σ t j
    · obtain ⟨j, lt, high⟩ := earlier
      exact ih j lt high
    · exact ⟨n, hn, fun j lt => Nat.le_of_not_gt fun high => earlier ⟨j, lt, high⟩⟩

/-- Descend the bound only if it is never attained. -/
theorem maximum_count (bounded : ∀ j, changed σ t j ≤ k) :
    ∃ i, ∀ j, changed σ t j ≤ changed σ t i := by
  induction k with
  | zero => exact ⟨0, bounded⟩
  | succ k ih =>
    by_cases hit : ∃ i, changed σ t i = k + 1
    · obtain ⟨i, eq⟩ := hit
      exact ⟨i, fun j => by rw [eq]; exact bounded j⟩
    · apply ih
      intro j
      have ne : changed σ t j ≠ k + 1 := fun eq => hit ⟨j, eq⟩
      have le := bounded j
      omega

theorem zero_changes (zero : changed σ t i = 0) : σ (t + i) = σ t := by
  induction i with
  | zero => rfl
  | succ i ih =>
    change changed σ t (i + 1) = 0 at zero
    by_cases same : σ (t + i + 1) = σ (t + i)
    · rw [changed_stutter same] at zero
      exact same.trans (ih zero)
    · rw [changed_change same] at zero
      omega

/-- No change remains after an attained maximum. Progress rules out waiting
there forever with an enabled exit, even if the actual steps are all stutters. -/
theorem terminal_of_max (progress : b.Progresses σ)
    (top : ∀ j, changed σ t j ≤ changed σ t i) :
    ∀ w ∈ b.edges (σ (t + i)), w = σ (t + i) := by
  have stable (d : Nat) : σ (t + i + d) = σ (t + i) := by
    have le := top (i + d)
    rw [changed_split] at le
    exact zero_changes (by omega)
  obtain ⟨m, le, event⟩ := progress (t + i)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rcases event with step | dead
  · exact False.elim (step ((stable (d + 1)).trans (stable d).symm))
  · rw [stable d] at dead
    exact dead

theorem terminal_persists (runs : b.Runs σ) (dead : ∀ w ∈ b.edges (σ t), w = σ t)
    (m : Nat) (le : t ≤ m) : σ m = σ t := by
  suffices fixed : ∀ d, σ (t + d) = σ t by
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    exact fixed d
  intro d
  induction d with
  | zero => rfl
  | succ d ih =>
    have move := runs (t + d)
    rw [ih] at move
    exact Or.elim move id (dead _)

/-- The implication on the left is precisely the obligation of
`Timed.Sat (.within k p q)` at `t`. Only the goal is transported between states.
The trigger is always evaluated at its original position. -/
theorem miss_iff (behavior : b.Behaves σ) (fair : f.Fair σ) (progress : b.Progresses σ)
    (still : q.still = true) :
    (¬ (p.Sat P σ t → ∃ j, changed σ t j ≤ k ∧ q.Sat P σ (t + j))) ↔
    p.Sat P σ t ∧ ∃ i, (Crossing P σ t k q i ∨ Parked b P σ t k q i) ∧
      b.Runs (fun j => σ (t + i + j)) ∧ f.Fair (fun j => σ (t + i + j)) ∧
      b.Progresses (fun j => σ (t + i + j)) := by
  constructor
  · intro miss
    have trigger : p.Sat P σ t :=
      Classical.byContradiction fun no => miss fun h => False.elim (no h)
    have absent (j : Nat) (few : changed σ t j ≤ k) : ¬ q.Sat P σ (t + j) :=
      fun goal => miss fun _ => ⟨j, few, goal⟩
    refine ⟨trigger, ?_⟩
    by_cases over : ∃ j, k < changed σ t j
    · obtain ⟨i, high, before⟩ := first_crossing over
      exact ⟨i, .inl ⟨high, fun j lt => ⟨before j lt, absent j (before j lt)⟩⟩,
        suffix behavior.2 fair progress (t + i)⟩
    · have bounded : ∀ j, changed σ t j ≤ k :=
        fun j => Nat.le_of_not_gt fun high => over ⟨j, high⟩
      obtain ⟨i, top⟩ := maximum_count bounded
      exact ⟨i, .inr ⟨bounded, terminal_of_max progress top, fun j _ => absent j (bounded j)⟩,
        suffix behavior.2 fair progress (t + i)⟩
  · rintro ⟨trigger, i, witness, _⟩ response
    obtain ⟨j, few, goal⟩ := response trigger
    rcases witness with ⟨high, before⟩ | ⟨_, dead, through⟩
    · by_cases lt : j < i
      · exact (before j lt).2 goal
      · exact (Nat.not_lt_of_ge (Nat.le_trans (changed_mono (σ := σ) (n := t) (Nat.le_of_not_lt lt)) few)) high
    · by_cases le : j ≤ i
      · exact through j le goal
      · have same := terminal_persists behavior.2 dead (t + j) (by omega)
        exact through i (Nat.le_refl i) ((Form.sat_still (P := P) same still).mp goal)

end F0.V11.DeadlineSplit
