import V11Past

/-!
# Completing a past prefix fairly

The given history is checked only through position `n`. The continuation supplies the
step out of that position. Fairness transfers from the suffix, while the past formula
keeps every position of the prefix, including stutters. This gives no source verdict.
-/

namespace F0.V11

/-- Agreement through the current position suffices, even inside nested past operators. -/
theorem Past.sat_prefix {α} {P : α → V → Prop} {σ τ : Nat → V} {n : Nat}
    (p : Past α) (same : ∀ i, i ≤ n → σ i = τ i) :
    p.Sat P σ n ↔ p.Sat P τ n := by
  suffices ∀ m, m ≤ n → (p.Sat P σ m ↔ p.Sat P τ m) from this n (Nat.le_refl n)
  induction p <;> intro m hm <;> simp only [Past.Sat]
  case atom a => rw [same m hm]
  case not p ih => exact not_congr (ih m hm)
  case and p q left right => exact and_congr (left m hm) (right m hm)
  case or p q left right => exact or_congr (left m hm) (right m hm)
  case implies p q left right => exact imp_congr (left m hm) (right m hm)
  case once p ih =>
    exact exists_congr fun k => and_congr_right fun hk => ih k (Nat.le_trans hk hm)
  case historically p ih =>
    exact forall_congr' fun k => imp_congr_right fun hk => ih k (Nat.le_trans hk hm)
  case since p q left right =>
    refine exists_congr fun k => and_congr_right fun hk => ?_
    refine and_congr (right k (Nat.le_trans hk hm)) ?_
    exact forall_congr' fun i => imp_congr_right fun _ =>
      imp_congr_right fun hi => left i (Nat.le_trans hi hm)
  case prevDistinct p ih =>
    refine exists_congr fun k => and_congr_right fun hk => ?_
    have kn := Nat.le_trans (Nat.le_of_lt hk) hm
    refine and_congr ?_ (and_congr ?_ (ih k kn))
    · rw [same k kn, same m hm]
    · refine forall_congr' fun i => imp_congr_right fun _ => imp_congr_right fun hi => ?_
      rw [same i (Nat.le_trans hi hm), same m hm]
  case previously p ih =>
    refine exists_congr fun k => and_congr_right fun hk => ?_
    exact ih k (by omega)
  case weakPreviously p ih =>
    refine forall_congr' fun k => imp_congr_right fun hk => ?_
    exact ih k (by omega)

/-- Share the endpoint. Inserting an extra copy would add a stutter. -/
def splice (σ τ : Nat → V) (n i : Nat) : V :=
  if i < n then σ i else τ (i - n)

theorem splice_prefix {σ τ : Nat → V} {n : Nat} (join : τ 0 = σ n) (i : Nat) (hi : i ≤ n) :
    splice σ τ n i = σ i := by
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact ite_eq_left lt
  · simp [splice, join]

theorem splice_suffix (σ τ : Nat → V) (n i : Nat) : splice σ τ n (n + i) = τ i := by
  unfold splice
  rw [ite_eq_right (Nat.not_lt_of_ge (Nat.le_add_right n i)), Nat.add_sub_cancel_left]

/-- Split a move or cleanliness obligation at the cut. The suffix owes every edge
starting with its first, even if the earlier history already breaks the formula. -/
theorem splice_steps_iff {σ τ : Nat → V} {n : Nat} (join : τ 0 = σ n) (Q : V → V → Prop) :
    (∀ i, Q (splice σ τ n i) (splice σ τ n (i + 1))) ↔
      (∀ i, i < n → Q (σ i) (σ (i + 1))) ∧ ∀ i, Q (τ i) (τ (i + 1)) := by
  have before (i : Nat) (h : i < n) :
      Q (splice σ τ n i) (splice σ τ n (i + 1)) ↔ Q (σ i) (σ (i + 1)) := by
    rw [splice_prefix join i (Nat.le_of_lt h), splice_prefix join (i + 1) h]
  have afterCut (i : Nat) :
      Q (splice σ τ n (n + i)) (splice σ τ n (n + i + 1)) ↔ Q (τ i) (τ (i + 1)) := by
    rw [Nat.add_assoc, splice_suffix, splice_suffix]
  constructor
  · intro all
    exact ⟨fun i h => (before i h).mp (all i), fun i => (afterCut i).mp (all (n + i))⟩
  · rintro ⟨front, back⟩ i
    by_cases h : i < n
    · exact (before i h).mpr (front i h)
    · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
      exact (afterCut j).mpr (back j)

/-- Use a specific witness of `Continues`, keeping both its exact suffix and the given history. -/
theorem TemporalContext.splice_fair {c : TemporalContext} {σ τ : Nat → V} {n : Nat}
    (start : σ 0 ∈ c.base.starts) (steps : ∀ i, i < n → c.base.Moves (σ i) (σ (i + 1)))
    (join : τ 0 = σ n) (runs : c.base.Runs τ) (fair : c.fairness.Fair τ) :
    c.base.Behaves (splice σ τ n) ∧ c.fairness.Fair (splice σ τ n) := by
  refine ⟨⟨?_, (splice_steps_iff join c.base.Moves).mpr ⟨steps, runs⟩⟩,
    (Fairness.fair_shift (f := c.fairness) (σ := splice σ τ n) (n := n) (splice_suffix σ τ n)).mpr fair⟩
  rw [splice_prefix join 0 (Nat.zero_le n)]
  exact start

/-- Conversely, a fair run cannot visit a state with no fair continuation. -/
theorem TemporalContext.continues_of_fair {c : TemporalContext} {σ : Nat → V}
    (runs : c.base.Runs σ) (fair : c.fairness.Fair σ) (n : Nat) : c.Continues (σ n) :=
  ⟨fun i => σ (n + i), rfl, fun i => runs (n + i),
    (Fairness.fair_shift (σ := σ) (τ := fun i => σ (n + i)) (n := n) fun _ => rfl).mp fair⟩

/-- The failure is at the very same position. A source counterexample would additionally
need all diagnostics, predicates, step and refinement checks on the completed behavior. -/
theorem TemporalContext.Continues.failing_past {c : TemporalContext} {σ : Nat → V} {n : Nat}
    {α} {P : α → V → Prop} {p : Past α} (cont : c.Continues (σ n))
    (start : σ 0 ∈ c.base.starts) (steps : ∀ i, i < n → c.base.Moves (σ i) (σ (i + 1)))
    (bad : ¬ p.Sat P σ n) :
    ∃ ρ, c.base.Behaves ρ ∧ c.fairness.Fair ρ ∧ (∀ i, i ≤ n → ρ i = σ i) ∧
      ¬ p.Sat P ρ n ∧ ¬ (Timed.always p).Sat P ρ := by
  obtain ⟨τ, join, runs, fair⟩ := cont
  obtain ⟨behavior, kept⟩ := TemporalContext.splice_fair (c := c) (σ := σ) (τ := τ) (n := n)
    start steps join runs fair
  have fails : ¬ p.Sat P (splice σ τ n) n :=
    fun h => bad ((p.sat_prefix (P := P) (splice_prefix join)).mp h)
  exact ⟨splice σ τ n, behavior, kept, splice_prefix join, fails, fun all => fails (all n)⟩

end F0.V11
