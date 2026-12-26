import ProgressSchedule

/-!
# The rule for a proposed invariant, rank and helpful clause

`Ranked` has one clause that helps everywhere. Here the clause may depend on the state, as in the rule of Manna and
Pnueli for just requirements: while the goal is not reached, a step lowers the rank, or it keeps both the rank and the
clause that helps. So a clause that helps stays enabled until a fair behavior takes it.

The other half is `serves`: a fair behavior goes on from every state, whatever the rank. Without it an eventuality may
hold because no behavior is fair, and `TemporalContext.Holds` asks for it as `closed`.
-/

namespace F0.V11.Progress

/-- Within `R` and until `Q`, the clause that `help` names is enabled. A step reaches `Q`, or it stays in `R` and lowers the
rank or keeps the rank and the clause. A step that takes the action of the clause reaches `Q` or lowers the rank. -/
structure Helped (p : Program) (f : Fairness) (R Q : V → Prop) (rank : V → Nat) (help : V → Clause) : Prop where
  clause : ∀ v, R v → ¬ Q v → help v ∈ f.clauses
  enabled : ∀ v, R v → ¬ Q v → Enabled f (help v) v
  kept : ∀ v, R v → ¬ Q v → ∀ w ∈ p.edges v,
    Q w ∨ (R w ∧ (rank w < rank v ∨ (rank w = rank v ∧ help w = help v)))
  falls : ∀ v, R v → ¬ Q v → ∀ w ∈ p.edges v, f.Takes (help v) v w → Q w ∨ rank w < rank v

/-- **Progress.** A fair run that is in `R` at some place reaches `Q` from there on. A state may be in `Q` already, and a
run may stutter anywhere. -/
theorem Helped.eventually {p f R Q rank help} (r : Helped p f R Q rank help) {σ : Nat → V} (runs : p.Runs σ)
    (fair : f.Fair σ) : ∀ {n}, R (σ n) → ∃ m, n ≤ m ∧ Q (σ m) := by
  have main : ∀ b n, rank (σ n) < b → R (σ n) → ∃ m, n ≤ m ∧ Q (σ m) := by
    intro b
    induction b with
    | zero => intro n lt; omega
    | succ b ih =>
      intro n lt inside
      apply Classical.byContradiction
      intro none_
      have never : ∀ m, n ≤ m → ¬ Q (σ m) := fun m le q => none_ ⟨m, le, q⟩
      have low : ∀ m, n ≤ m → R (σ m) → ¬ rank (σ m) < rank (σ n) := fun m le i lt' =>
        let ⟨k, le', q⟩ := ih m (by omega) i
        never k (by omega) q
      have stay : ∀ d, R (σ (n + d)) ∧ rank (σ (n + d)) = rank (σ n) ∧ help (σ (n + d)) = help (σ n) := by
        intro d
        induction d with
        | zero => exact ⟨inside, rfl, rfl⟩
        | succ d ih' =>
          obtain ⟨i, same, clause⟩ := ih'
          rcases runs (n + d) with still | edge
          · rw [show n + (d + 1) = n + d + 1 from rfl, still]
            exact ⟨i, same, clause⟩
          · obtain ⟨i', next⟩ := (r.kept _ i (never _ (by omega)) _ edge).resolve_left (never _ (by omega))
            rcases next with less | ⟨eq, k⟩
            · exact absurd (same ▸ less) (low (n + d + 1) (by omega) i')
            · exact ⟨i', eq.trans same, k.trans clause⟩
      have at_ : ∀ m, n ≤ m → R (σ m) ∧ rank (σ m) = rank (σ n) ∧ help (σ m) = help (σ n) := by
        intro m le
        have := stay (m - n)
        rwa [show n + (m - n) = m by omega] at this
      have on : ∀ m, n ≤ m → ¬ f.Disabled (help (σ n)) (σ m) := by
        intro m le
        obtain ⟨i, _, k⟩ := at_ m le
        exact k ▸ (r.enabled _ i (never m le)).not_disabled
      have often : ∀ i, ∃ m, i ≤ m ∧ f.Takes (help (σ n)) (σ m) (σ (m + 1)) := by
        rcases fair _ (r.clause _ inside (never n (Nat.le_refl _))) with off | takes
        · exfalso
          split at off
          · obtain ⟨m, le, d⟩ := off n
            exact on m le d
          · obtain ⟨i, d⟩ := off
            exact on (max n i) (by omega) (d _ (by omega))
        · exact takes
      obtain ⟨m, le, takes⟩ := often n
      obtain ⟨i, same, k⟩ := at_ m le
      have edge := (runs m).resolve_left (changed takes)
      have fall := (r.falls _ i (never m le) _ edge (k.symm ▸ takes)).resolve_left (never (m + 1) (by omega))
      exact low (m + 1) (by omega) (at_ (m + 1) (by omega)).1 (same ▸ fall)
  exact fun {n} inside => main _ n (Nat.lt_succ_self _) inside

/-- One clause that helps everywhere is a case of it. -/
theorem Ranked.helped {p f k I Q rank} (r : Ranked p f k I Q rank) : Helped p f I Q rank fun _ => k where
  clause _ _ _ := r.clause
  enabled := r.enabled
  kept v i q w m := (r.kept v i q w m).imp id fun h =>
    ⟨h.1, (Nat.lt_or_ge (rank w) (rank v)).imp id fun ge => ⟨Nat.le_antisymm h.2 ge, rfl⟩⟩
  falls := r.falls

end F0.V11.Progress
