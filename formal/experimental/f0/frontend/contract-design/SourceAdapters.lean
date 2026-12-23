import SourceStatement
import FiniteCheck

namespace SourceDraft
open SourceSem Frontend.Finite

def result (g : Surface.Graph) (m : String) (coverage : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => F0.Canonical.Safe g m coverage
  | .violation tr f => F0.Canonical.Violation g m coverage tr f

theorem fromCanonical {g m scope pending c coverage out}
    (bound : F0.Canonical.Bound g m coverage c)
    (metadata : Scope.omitted scope = omitted c.plan)
    (requests : pending = c.plan.pending)
    (full : scope = .Full → c.coverage = .full ∧
      c.plan.view.graph = c.plan.canonical ∧ pending = [])
    (nonempty : c.starts ≠ [])
    (assumptions : checkAssumptions c.ctx c.ctx.frame.assumptions = none)
    (proof : result g m coverage out) : Claim g m scope [] pending out := by
  refine ⟨⟨c,[]⟩,?_,(F0.Canonical.identity bound).1,metadata,requests,rfl,full,
    nonempty,assumptions,?_⟩
  · simp [canonical,bound.1,Except.toOption]
  change Verdict c.ctx c.starts [] out
  cases out with
  | safe => exact (F0.Canonical.safe_iff bound).mp proof
  | violation tr f =>
    have h := (F0.Canonical.violation_iff bound tr f).mp proof
    cases tr with
    | nil => exact False.elim h
    | cons v vs => exact ⟨h.1,Or.inl rfl,h.2⟩

def outcome (w : Witness) : Outcome :=
  match w.failure with
  | none => .safe
  | some f => .violation w.states f

-- Only the benchmark uses this full-scope witness format. Search is
-- untrusted. Replay uses the same bound context as symbolic induction.
def replay (g : Surface.Graph) (m : String) (w : Witness) : Bool :=
  decide (w.policy = policy ∧ w.omitted = []) &&
    F0.Canonical.check g m .full (match w.failure with
      | none => F0.Canonical.closure w.states
      | some f => F0.Canonical.trace w.states f)

theorem checkedGraph {g m w} (ok : replay g m w) : result g m .full (outcome w) := by
  simp only [replay,Bool.and_eq_true] at ok
  have h := ok.2
  unfold outcome
  cases he : w.failure with
  | none =>
    rw [he] at h
    exact F0.Canonical.finiteSafe (states := w.states) h
  | some f =>
    rw [he] at h
    exact F0.Canonical.finiteViolation h

end SourceDraft
