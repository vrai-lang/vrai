import Canonical
import SemCheck

namespace F0.Canonical
open SourceSem

/-- Induction and finite closure have the same conclusion and input equation. -/
theorem inductionSafe {g m scope c} (bound : Bound g m scope c)
    (I : Val → Prop) (initial : ∀ v ∈ c.starts, I v)
    (preserve : ∀ v, I v → ∀ w, Follows c.ctx v w → I w)
    (clean : ∀ v, I v → diagnose c.ctx v = .ok none) : Safe g m scope := by
  apply (safe_iff bound).mpr
  intro v reached
  apply clean
  induction reached with
  | start h => exact initial _ h
  | step _ edge ih => exact preserve _ ih _ edge

def check (g : Surface.Graph) (m : String) (scope : Coverage) (test : Context → Bool) : Bool :=
  match read g m with
  | .error _ => false
  | .ok c => decide (c.coverage = scope) && test c

theorem checked {g m scope test} (ok : check g m scope test = true) :
    ∃ c, Bound g m scope c ∧ test c = true := by
  unfold check at ok
  split at ok <;> try contradiction
  rename_i c h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
  exact ⟨c,⟨h,ok.1⟩,ok.2⟩

def closure (states : List Val) (c : Context) := closedSafe c.ctx c.starts states

theorem finiteSafe {g m scope states}
    (ok : check g m scope (closure states) = true) : Safe g m scope := by
  obtain ⟨c,h,proof⟩ := checked ok
  simp only [closure,closedSafe,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at proof
  exact inductionSafe h (· ∈ states) proof.1 (fun v hv => (proof.2 v hv).1)
    (fun v hv => (proof.2 v hv).2)

def trace (tr : List Val) (f : Failure) (c : Context) : Bool :=
  match tr with
  | [] => false
  | v::vs => traceB c.ctx c.starts tr &&
    vs.all (fun x => decide (diagnose c.ctx x = .ok none)) &&
    decide (diagnose c.ctx v = .ok (some f))

theorem finiteViolation {g m scope tr f}
    (ok : check g m scope (trace tr f) = true) : Violation g m scope tr f := by
  obtain ⟨c,h,proof⟩ := checked ok
  apply (violation_iff h tr f).mpr
  cases tr with
  | nil => contradiction
  | cons v vs =>
    simp only [trace,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at proof
    exact ⟨traceB_sound proof.1.1,proof.1.2,proof.2⟩

end F0.Canonical
