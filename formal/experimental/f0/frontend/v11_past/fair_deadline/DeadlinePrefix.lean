import V11PastCert
import V11PastPrefix

/-!
# A missed deadline on a finite prefix

The cut must already be over budget. A goal on the cut is then harmless to the
counterexample. A dead end reached before crossing needs a different argument.
This proves a fact about behaviors only, without reading or certifying a source.
-/

namespace F0.V11

/-- Count from the original trigger, including the edge into the shared endpoint. -/
theorem changed_splice_prefix {σ τ : Nat → V} {n t i : Nat}
    (join : τ 0 = σ n) (before : t + i ≤ n) :
    changed (splice σ τ n) t i = changed σ t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have le : t + i ≤ n := by omega
    simp only [changed, ih le, splice_prefix join (t + i) le, splice_prefix join (t + i + 1) before]

/-- Once the budget is exceeded, even an infinite stretch of stutters cannot restore it. -/
theorem changed_over_budget {σ : Nat → V} {t i j k : Nat}
    (over : k < changed σ t i) (later : i ≤ j) : k < changed σ t j :=
  Nat.lt_of_lt_of_le over (changed_mono later)

/-- The suffix supplies progress arbitrarily far out, independently of fairness. -/
theorem Program.Progresses.splice {b : Program} {τ : Nat → V}
    (progress : b.Progresses τ) (σ : Nat → V) (n : Nat) :
    b.Progresses (F0.V11.splice σ τ n) := by
  intro i
  obtain ⟨m, le, step⟩ := progress i
  refine ⟨n + m, by omega, ?_⟩
  rw [Nat.add_assoc, splice_suffix, splice_suffix]
  exact step

/-- The very same trigger survives, and no offset on the completed run can answer it. -/
theorem splice_miss_at {α} {P : α → V → Prop} {p q : Form α}
    {σ τ : Nat → V} {t n k : Nat}
    (hp : p.still = true) (hq : q.still = true) (join : τ 0 = σ n)
    (le : t ≤ n) (trigger : p.Sat P σ t)
    (absent : ∀ i, t + i ≤ n → changed σ t i ≤ k → ¬ q.Sat P σ (t + i))
    (over : k < changed σ t (n - t)) :
    p.Sat P (splice σ τ n) t ∧
      ¬ ∃ i, changed (splice σ τ n) t i ≤ k ∧ q.Sat P (splice σ τ n) (t + i) := by
  refine ⟨(Form.sat_still (P := P) (splice_prefix join t le) hp).mpr trigger, ?_⟩
  rintro ⟨i, few, goal⟩
  by_cases before : t + i ≤ n
  · rw [changed_splice_prefix join before] at few
    exact absent i before few ((Form.sat_still (P := P) (splice_prefix join (t + i) before) hq).mp goal)
  · have crossed : k < changed (splice σ τ n) t (n - t) := by
      rw [changed_splice_prefix (t := t) (i := n - t) join (by omega)]
      exact over
    exact Nat.not_lt_of_ge few (changed_over_budget (j := i) crossed (by omega))

/-- Complete a legal prefix with the particular matching fair, progressing run.
The suffix need not start at an initial state of the program. -/
theorem TemporalContext.splice_deadline {c : TemporalContext}
    {α} {P : α → V → Prop} {p q : Form α} {σ τ : Nat → V} {t n k : Nat}
    (start : σ 0 ∈ c.base.starts) (steps : ∀ i, i < n → c.base.Moves (σ i) (σ (i + 1)))
    (hp : p.still = true) (hq : q.still = true) (le : t ≤ n) (trigger : p.Sat P σ t)
    (absent : ∀ i, t + i ≤ n → changed σ t i ≤ k → ¬ q.Sat P σ (t + i))
    (over : k < changed σ t (n - t))
    (join : τ 0 = σ n) (runs : c.base.Runs τ) (fair : c.fairness.Fair τ)
    (progress : c.base.Progresses τ) :
    c.base.Behaves (splice σ τ n) ∧ c.fairness.Fair (splice σ τ n) ∧
      (Timed.within k p q).About c.base (splice σ τ n) ∧
      ¬ (Timed.within k p q).Sat P (splice σ τ n) := by
  obtain ⟨behavior, kept⟩ := TemporalContext.splice_fair (c := c) (σ := σ) (τ := τ) (n := n)
    start steps join runs fair
  obtain ⟨atTrigger, miss⟩ := splice_miss_at hp hq join le trigger absent over
  exact ⟨behavior, kept, progress.splice σ n, fun sat => miss (sat t atTrigger)⟩

end F0.V11
