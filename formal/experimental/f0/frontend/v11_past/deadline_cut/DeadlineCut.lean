import V11PastCert

/-!
# Checking the supplied end of a deadline history

A goal-free cycle can justify a miss before the supplied history shows a
crossing or a terminal state. This check classifies just the endpoint. Replay
remains responsible for the trigger, goal, legality, progress and fairness.
-/

namespace F0.V11.DeadlineCut

inductive Result where
  | crossing
  | parked
  | rejected
  | exhausted
  deriving Repr, DecidableEq

/-- Bound both the history through the endpoint and the representation of the
loop. Reserve one position for the head. Only measure the stem after a bounded
drop has shown that it fits. -/
def fits (cap : Nat) (l : Loop V) (x : Miss) : Bool :=
  Nat.blt (x.at_ + x.far) cap &&
    (l.stem.drop (cap - 1)).isEmpty &&
    (l.tail.drop (cap - 1 - l.stem.length)).isEmpty

/-- The last step can cross the bound only if its predecessor was in budget.
For parking, examine all original successors, even those off the loop. -/
def check (cap : Nat) (p : Program) (l : Loop V) (x : Miss) (k : Nat) : Result :=
  if fits cap l x then
    if k < changed l.run x.at_ x.far then
      if changed l.run x.at_ (x.far - 1) ≤ k then .crossing else .rejected
    else
      if (legal.steps p (l.run (x.at_ + x.far))).all (·.same (l.run (x.at_ + x.far))) then
        .parked
      else .rejected
  else .exhausted

variable {cap k : Nat} {p : Program} {l : Loop V} {x : Miss}

theorem fits_iff : fits cap l x = true ↔
    x.at_ + x.far + 1 ≤ cap ∧ l.stem.length + 1 + l.tail.length ≤ cap := by
  simp only [fits, Bool.and_eq_true, Nat.blt_eq, List.isEmpty_iff_length_eq_zero, List.length_drop]
  omega

theorem exhausted_iff : check cap p l x k = .exhausted ↔ fits cap l x ≠ true := by
  unfold check
  split
  · rename_i ok
    refine iff_of_false ?_ (fun h => h ok)
    split <;> split <;> decide
  · rename_i no
    exact iff_of_true rfl no

theorem before_iff {σ : Nat → V} {t far : Nat} :
    changed σ t (far - 1) ≤ k ↔ ∀ i, i < far → changed σ t i ≤ k := by
  constructor
  · intro last i lt
    exact Nat.le_trans (changed_mono (by omega : i ≤ far - 1)) last
  · intro earlier
    cases far with
    | zero => exact Nat.zero_le _
    | succ n => exact earlier n (Nat.lt_succ_self n)

theorem crossing_iff (ok : fits cap l x = true) :
    check cap p l x k = .crossing ↔
      k < changed l.run x.at_ x.far ∧ ∀ i, i < x.far → changed l.run x.at_ i ≤ k := by
  rw [check, ite_eq_left ok, ← before_iff]
  split
  · rename_i over
    simp only [over, true_and]
    split
    · rename_i last
      exact iff_of_true rfl last
    · rename_i no
      exact iff_of_false (by decide) no
  · rename_i low
    split <;> exact iff_of_false (by decide) (fun h => low h.1)

theorem parked_iff (ok : fits cap l x = true) :
    check cap p l x k = .parked ↔
      changed l.run x.at_ x.far ≤ k ∧
      ∀ w ∈ p.edges (l.run (x.at_ + x.far)), w = l.run (x.at_ + x.far) := by
  rw [check, ite_eq_left ok]
  split
  · rename_i over
    split <;> exact iff_of_false (by decide) (fun h => Nat.not_le_of_gt over h.1)
  · rename_i low
    simp only [Nat.le_of_not_gt low, true_and]
    split
    · rename_i dead
      exact iff_of_true rfl fun w hw => same_iff.mp (List.all_eq_true.mp dead w (mem_steps_iff.mpr hw))
    · rename_i exit
      exact iff_of_false (by decide) fun dead => exit (List.all_eq_true.mpr fun w hw =>
        same_iff.mpr (dead w (mem_steps_iff.mp hw)))

/-- Every later step of a legal run from this endpoint must stutter. -/
theorem parked_budget {σ : Nat → V} {t far : Nat} (runs : p.Runs σ)
    (few : changed σ t far ≤ k) (dead : ∀ w ∈ p.edges (σ (t + far)), w = σ (t + far)) :
    ∀ i, changed σ t i ≤ k := by
  have fixed (d : Nat) : σ (t + far + d) = σ (t + far) := by
    induction d with
    | zero => rfl
    | succ d ih =>
      have move := runs (t + far + d)
      rw [ih] at move
      exact Or.elim move id (dead _)
  intro i
  rcases Nat.le_total i far with le | le
  · exact Nat.le_trans (changed_mono le) few
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
    rw [changed_split, changed_still (σ := σ) (n := t + far) (i := d) (fun j _ => fixed j), Nat.add_zero]
    exact few

variable {goal : Nat → Prop}

/-- Instantiate goal with the replayed formula's satisfaction on this run.
A goal on the crossing step itself is allowed. -/
theorem crossing_sound (ok : fits cap l x = true) (cut : check cap p l x k = .crossing)
    (absent : ∀ i, changed l.run x.at_ i ≤ k → ¬ goal (x.at_ + i)) :
    k < changed l.run x.at_ x.far ∧
      ∀ i, i < x.far → changed l.run x.at_ i ≤ k ∧ ¬ goal (x.at_ + i) := by
  obtain ⟨over, earlier⟩ := (crossing_iff ok).mp cut
  exact ⟨over, fun i lt => ⟨earlier i lt, absent i (earlier i lt)⟩⟩

/-- Parking keeps every offset in budget, including the endpoint and tail. -/
theorem parked_sound (ok : fits cap l x = true) (cut : check cap p l x k = .parked)
    (runs : p.Runs l.run) (absent : ∀ i, changed l.run x.at_ i ≤ k → ¬ goal (x.at_ + i)) :
    (∀ i, changed l.run x.at_ i ≤ k) ∧
    (∀ w ∈ p.edges (l.run (x.at_ + x.far)), w = l.run (x.at_ + x.far)) ∧
    ∀ i, ¬ goal (x.at_ + i) := by
  obtain ⟨few, dead⟩ := (parked_iff ok).mp cut
  have all := parked_budget runs few dead
  exact ⟨all, dead, fun i => absent i (all i)⟩

end F0.V11.DeadlineCut
