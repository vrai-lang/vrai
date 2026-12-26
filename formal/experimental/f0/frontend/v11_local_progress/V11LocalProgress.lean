import V11RecurrenceCert
import V11ConfinedFast

/-!
# Local certificates for constrained persistence and progress

Use the existing SafeQ statement and source reader. Only whole-behavior
duties are eligible. In particular an invariant cannot be discharged by
checking just the admitted part of the state space.
-/

namespace F0.V11.LocalProgress

def idle (f : Fairness) (v : V) : Bool :=
  f.clauses.all fun k => f.idle k v

theorem constant {c : ConfinedContext} {v} (ok : idle c.fairness v = true) : c.Continues v := by
  refine ⟨fun _ => v, rfl, fun _ => .inl rfl, ?_⟩
  intro k hk
  have disabled := Fairness.idle_iff.mp (List.all_eq_true.mp ok k hk)
  left
  split
  · exact fun n => ⟨n, Nat.le_refl _, disabled⟩
  · exact ⟨0, fun _ _ => disabled⟩

/-- A sufficient condition for machine closure. A raw exit may prevent a
fair stutter, but can never be used to reach one. -/
def extension (c : ConfinedContext) (v : V) : Bool :=
  idle c.fairness v || (onward c.context v).any (idle c.fairness)

theorem continues {c v} (ok : extension c v = true) : c.Continues v := by
  rcases Bool.or_eq_true _ _ |>.mp ok with done | step
  · exact constant done
  · obtain ⟨w, hw, ends⟩ := List.any_eq_true.mp step
    exact (constant (c := c) ends).before (.inr (mem_onward.mp hw))

private def test (j : JudgedQ) (i : Nat) (v : V) : Bool :=
  said ((j.about (.atom i)).truth i v)

/-- P entails Q and Q persists after every admitted step. -/
def stable (c : ConfinedContext) (j : JudgedQ) (a b : Nat) (v : V) : Bool :=
  (!test j a v || test j b v) && (!test j b v || (onward c.context v).all (test j b))

/-- If the reply is still owed, fairness rules out stuttering forever
and every admitted change answers. -/
def responds (c : ConfinedContext) (j : JudgedQ) (a b : Nat) (v : V) : Bool :=
  !test j a v || test j b v || (!idle c.fairness v &&
    (onward c.context v).all fun w => w.same v || test j b w)

def checks (c : ConfinedContext) (j : JudgedQ) (v : V) : Form Nat → Bool
  | .always (.implies (.atom a) (.always (.atom b))) => stable c j a b v
  | .leadsTo (.atom a) (.atom b) => responds c j a b v
  | _ => false

def accepts (c : ConfinedContext) (j : JudgedQ) (v : V) : Duty → Bool
  | .live p => j.answered p v && checks c j v p
  | _ => false

def row (c : ConfinedContext) (v : V) : Bool :=
  c.fairness.answered v && extension c v &&
    c.judged.all fun j => j.duties.all (accepts c j v)

theorem stable_sound {c : ConfinedContext} {j a b σ}
    (ok : ∀ v, c.context.Within v → stable c j a b v = true)
    (run : c.context.Behaves σ) (m : Nat) (start : test j a (σ m) = true) :
    ∀ n, m ≤ n → test j b (σ n) = true := by
  intro n ge
  induction ge with
  | refl =>
    have h := (Bool.and_eq_true _ _ |>.mp (ok _ (run.within m))).1
    simpa only [start, Bool.not_true, Bool.false_or] using h
  | @step n ge ih =>
    rcases Context.runs_onward run.runs n with eq | step
    · rwa [eq]
    · have h := (Bool.and_eq_true _ _ |>.mp (ok _ (run.within n))).2
      simp only [ih, Bool.not_true, Bool.false_or] at h
      exact List.all_eq_true.mp h _ step

theorem responds_sound {c : ConfinedContext} {j a b σ}
    (ok : ∀ v, c.context.Within v → responds c j a b v = true)
    (run : c.context.Behaves σ) (fair : c.fairness.Fair σ) (m : Nat)
    (start : test j a (σ m) = true) : ∃ n, m ≤ n ∧ test j b (σ n) = true := by
  apply Classical.byContradiction
  intro no
  have miss : ∀ n, m ≤ n → test j b (σ n) ≠ true := fun n hn h => no ⟨n, hn, h⟩
  have h := ok _ (run.within m)
  simp only [responds, start, Bool.not_true, Bool.false_or,
    Bool.eq_false_iff.mpr (miss m (Nat.le_refl _)), Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true] at h
  have still : ∀ n, m ≤ n → σ n = σ m := by
    intro n ge
    induction ge with
    | refl => rfl
    | @step n ge ih =>
      rcases Context.runs_onward run.runs n with eq | step
      · exact eq.trans ih
      · rw [ih] at step
        have move := Bool.or_eq_true _ _ |>.mp (List.all_eq_true.mp h.2 _ step)
        exact same_iff.mp (move.resolve_right (miss _ (Nat.le.step ge)))
  exact h.1 (List.all_eq_true.mpr fun k hk => Fairness.idle_iff.mpr (Recurrence.quiet (fair k hk) still))

theorem checked_live {c : ConfinedContext} {j p σ}
    (ok : ∀ v, c.context.Within v → checks c j v p = true)
    (run : c.context.Behaves σ) (fair : c.fairness.Fair σ) : (j.about p).Sat σ := by
  have h := ok _ (run.within 0)
  unfold checks at h
  split at h
  · rename_i a b
    intro m _ start n ge
    exact said_iff.mp (stable_sound (a := a) (b := b) (j := j) ok run m (said_iff.mpr start) n ge)
  · rename_i a b
    intro m _ start
    obtain ⟨n, ge, reply⟩ := responds_sound (a := a) (b := b) (j := j) ok run fair m (said_iff.mpr start)
    exact ⟨n, ge, said_iff.mp reply⟩
  · cases h

theorem checked {g m scope c all ns}
    (bound : BoundQ g m scope c)
    (complete : c.standings.map Prod.fst = c.judged.map (·.at_))
    (free : c.refined.steps.properties = [] ∧ c.refined.refined = [])
    (first : FastC.starts c.context all ns = true) (body : FastC.Covered c.context all all)
    (begins : c.base.starts.any (admitted c.context none) = true)
    (rows : all.every (row c) = true) : SafeQ g m scope (c.standings.map Prod.fst) := by
  rw [complete]
  have inside := FastC.inside first body
  have check := fun v hv => Tree.every_mem rows (inside v hv)
  simp only [row, Bool.and_eq_true, List.all_eq_true] at check
  obtain ⟨v, hv, ok⟩ := List.any_eq_true.mp begins
  have here : c.context.Within v := Context.Within.start hv (admitted_iff.mp ok)
  refine ⟨c, bound, ⟨(StepContext.safe_nil free.1).mpr (FastC.closed first body), by simp [free.2]⟩, ?_⟩
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  refine ⟨j, hj, rfl, ⟨v, hv, admitted_iff.mp ok⟩,
    fun w hw => Fairness.answered_iff.mp (check w hw).1.1,
    fun w hw => continues (check w hw).1.2, ?_⟩
  intro d hd
  have good := fun w hw => (check w hw).2 j hj d hd
  have once := good v here
  cases d with
  | live p =>
    simp only [accepts, Bool.and_eq_true] at good
    exact ⟨fun w hw => JudgedQ.answered_iff.mp (good w hw).1,
      fun _ run fair => checked_live (fun w hw => (good w hw).2) run fair⟩
  | _ => cases once

end F0.V11.LocalProgress
