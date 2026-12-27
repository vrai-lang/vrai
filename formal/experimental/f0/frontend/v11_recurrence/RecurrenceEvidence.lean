import RecurrenceStatementV11
import V11RecurrenceCert

namespace RecurrenceStatementV11
open F0.V11 F0.V11.Recurrence

/-- A changing successor common to all guards, or a fair stutter,
prevents this exclusion. Include goal states too. -/
def excludes (c : ConfinedContext) (r : Rule) (v : V) : Bool :=
  disjoint r.guards v && c.fairness.clauses.any fun k => !c.fairness.idle k v

theorem excluded {c : ConfinedContext} {r : Rule} {t : Tree}
    (starts : startsC c.context t = true) (safe : CleanC c.context t t)
    (all : t.every (excludes c r) = true) : ¬ possible c r := by
  rintro ⟨σ, run, fair, guards⟩
  obtain ⟨n, tail⟩ := common (P := fun k m =>
    σ (m + 1) = σ m ∨ r.guards.Takes k (σ m) (σ (m + 1))) guards
  have h := Tree.every_mem all (insideC starts safe _ (run.within n))
  simp only [excludes, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h
  obtain ⟨sep, k, mem, enabled⟩ := h
  apply enabled
  apply Fairness.idle_iff.mpr
  apply quiet (fair k mem)
  intro m ge
  induction ge with
  | refl => rfl
  | @step m ge ih =>
    by_cases step : σ (m + 1) = σ m
    · exact step.trans ih
    · rw [← ih] at sep
      exact False.elim (disjoint_sound (w := σ (m + 1)) sep fun j hj =>
        (tail m ge j hj).resolve_left step)

/-- A constant suffix at an admitted start or after one admitted change.
Raw disabledness, never the absence of an admitted move, licenses it. -/
def witness (c : ConfinedContext) : Bool :=
  c.base.starts.any fun v => admitted c.context none v &&
    (v :: onward c.context v).any fun w => c.fairness.clauses.all fun k => c.fairness.idle k w

theorem witnessed {c : ConfinedContext} (r : Rule) (h : witness c = true) : possible c r := by
  simp only [witness, List.any_eq_true, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨v, start, admit, w, step, idle⟩ := h
  let σ : Nat → V := fun n => if n = 0 then v else w
  have later : ∀ n, 1 ≤ n → σ n = w := fun _ hn => ite_eq_right (by omega)
  refine ⟨σ, ⟨start, admitted_iff.mp admit, ?_⟩, ?_, ?_⟩
  · intro n
    cases n with
    | zero => exact (List.mem_cons.mp step).imp_right mem_onward.mp
    | succ n => exact .inl rfl
  · intro k hk
    left
    have off := Fairness.idle_iff.mp (idle k hk)
    split
    · exact fun n => ⟨n+1, by omega, off⟩
    · exact ⟨1, fun m hm => by rw [later m hm]; exact off⟩
  · exact fun _ _ => ⟨1, fun m hm => .inl (by rw [later m hm, later (m+1) (by omega)])⟩

theorem claim {g m k d p} {c : ConfinedContext} {r : Rule}
    (scope : describe g m k = some d) (source : BoundQ g m c.base.scope c)
    (reading : readRule g m c k = some r)
    (proof : Recurrence.Claim g m c.base.scope k) (e : Evidence g m k c r p) :
    Claim g m k d p := by
  obtain ⟨other, rule, bound, read, holds⟩ := proof
  cases Except.ok.inj (source.1.symm.trans bound.1)
  cases Option.some.inj (reading.symm.trans read)
  exact ⟨scope, c, r, source, reading, holds, e⟩

end RecurrenceStatementV11
