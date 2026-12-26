import ProgressRule

/-!
# Progress through recurring opportunities

The strong action finishes the job. Whenever it cannot run, another fair action can, and
each of its changes either finishes the job or enables the strong action. Nothing requires
the opportunity to stay open, or prevents other actions from closing it immediately.
-/

namespace F0.V11.Progress

structure Window (f : Fairness) (finish open_ : Clause) (I Q : V → Prop) : Prop where
  strong : finish.strong = true
  first : finish ∈ f.clauses
  second : open_ ∈ f.clauses
  ready : ∀ v, I v → ¬ Q v → Enabled f finish v ∨ Enabled f open_ v
  opens : ∀ v w, I v → I w → ¬ Q v → ¬ Q w → f.Takes open_ v w → Enabled f finish v ∨ Enabled f finish w
  ends : ∀ v w, I v → ¬ Q v → f.Takes finish v w → Q w

theorem Window.eventually {f k l I Q} (r : Window f k l I Q) {σ : Nat → V}
    (inv : ∀ i, I (σ i)) (fair : f.Fair σ) (n : Nat) : ∃ m, n ≤ m ∧ Q (σ m) := by
  apply Classical.byContradiction
  intro none_
  have never : ∀ m, n ≤ m → ¬ Q (σ m) := fun m le q => none_ ⟨m, le, q⟩
  -- If the goal never comes, strong fairness forces permanent disablement.
  rcases fair k r.first with off | on
  · rw [r.strong] at off
    obtain ⟨i, disabled⟩ := off
    have ready : ∀ m, max i n ≤ m → Enabled f l (σ m) := by
      intro m le
      exact (r.ready _ (inv m) (never m (by omega))).resolve_left fun e => e.not_disabled (disabled m (by omega))
    -- From then on the second action is continuously enabled, so even weak fairness suffices.
    rcases fair l r.second with idle | turns
    · split at idle
      · obtain ⟨m, le, d⟩ := idle (max i n)
        exact (ready m le).not_disabled d
      · obtain ⟨j, d⟩ := idle
        exact (ready (max (max i n) j) (by omega)).not_disabled (d _ (by omega))
    · obtain ⟨m, le, takes⟩ := turns (max i n)
      rcases r.opens _ _ (inv m) (inv (m+1)) (never m (by omega)) (never (m+1) (by omega)) takes with e | e
      · exact e.not_disabled (disabled m (by omega))
      · exact e.not_disabled (disabled (m+1) (by omega))
  · obtain ⟨m, le, takes⟩ := on n
    exact never (m+1) (by omega) (r.ends _ _ (inv m) (never m le) takes)

end F0.V11.Progress
