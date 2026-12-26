import FilterResponse

/-!
# Recurrence after restrictions on the tail of a behavior

A premise may require that, for each action in a family, eventually every
change takes that action. The cut can differ for every instance. If two
instances cannot give the same change, the tail must be constant. Fairness
then excludes every constant tail at which some fair clause is enabled.
-/

namespace F0.V11.Progress.Suffix

def Only (r : Fairness) (σ : Nat → V) : Prop :=
  ∀ k ∈ r.clauses, ∃ n, ∀ m, n ≤ m → σ (m+1) = σ m ∨ r.Takes k (σ m) (σ (m+1))

def Separate (c : Context) (r : Fairness) : Prop :=
  ∃ a ∈ r.clauses, ∃ b ∈ r.clauses, ∀ v, c.Within v → ∀ w, c.Goes v w →
    r.Takes a v w → r.Takes b v w → False

def Covered (c : Context) (f : Fairness) (goal : V → Prop) : Prop :=
  ∀ v, c.Within v → goal v ∨ ∃ k ∈ f.clauses, Enabled f k v

theorem constant {c : Context} {r : Fairness} {σ}
    (disjoint : Separate c r) (run : c.Behavior σ) (only : Only r σ) :
    ∃ n, ∀ m, n ≤ m → σ m = σ n := by
  obtain ⟨a, ma, b, mb, sep⟩ := disjoint
  obtain ⟨i, left⟩ := only a ma
  obtain ⟨j, right⟩ := only b mb
  refine ⟨max i j, fun m le => ?_⟩
  induction le with
  | refl => rfl
  | @step m le ih =>
    refine Eq.trans ?_ ih
    by_cases same : σ (m+1) = σ m
    · exact same
    exact (sep _ (run.within m) _ ((run.step m).resolve_left same)
      ((left m (Nat.le_trans (Nat.le_max_left ..) le)).resolve_left same)
      ((right m (Nat.le_trans (Nat.le_max_right ..) le)).resolve_left same)).elim

theorem recurrent {c : Context} {f r : Fairness} {goal : V → Prop} {σ}
    (disjoint : Separate c r) (enabled : Covered c f goal)
    (run : c.Behavior σ) (fair : f.Fair σ) (only : Only r σ) :
    ∀ i, ∃ j, i ≤ j ∧ goal (σ j) := by
  obtain ⟨n, pin⟩ := constant disjoint run only
  rcases enabled _ (run.within n) with done | ⟨k, mem, on⟩
  · exact fun i => ⟨max i n, Nat.le_max_left .., (pin _ (Nat.le_max_right ..)).symm ▸ done⟩
  exfalso
  rcases fair k mem with off | often
  · apply on.not_disabled
    split at off
    · obtain ⟨m, le, d⟩ := off n
      exact pin _ le ▸ d
    · obtain ⟨m, d⟩ := off
      exact pin _ (Nat.le_max_left n m) ▸ d _ (Nat.le_max_right n m)
  · obtain ⟨m, le, step⟩ := often n
    exact changed step ((pin _ (Nat.le.step le)).trans (pin _ le).symm)

end F0.V11.Progress.Suffix
