import SourceStatement
import CanonicalEngines

namespace SourceDraft
open SourceSem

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
  refine ⟨c,bound.1,(F0.Canonical.identity bound).1,metadata,requests,rfl,full,
    nonempty,assumptions,?_⟩
  cases out with
  | safe => exact (F0.Canonical.safe_iff bound).mp proof
  | violation tr f => exact (F0.Canonical.violation_iff bound tr f).mp proof

section
open F0.Canonical
variable {g m scope pending c coverage}
    (bound : Bound g m coverage c)
    (metadata : Scope.omitted scope = omitted c.plan)
    (requests : pending = c.plan.pending)
    (full : scope = .Full → c.coverage = .full ∧
      c.plan.view.graph = c.plan.canonical ∧ pending = [])
    (nonempty : c.starts ≠ [])
    (assumptions : checkAssumptions c.ctx c.ctx.frame.assumptions = none)
include bound metadata requests full nonempty assumptions

theorem byInduction (I : Val → Prop) (initial : ∀ v ∈ c.starts, I v)
    (preserve : ∀ v, I v → ∀ w, Follows c.ctx v w → I w)
    (clean : ∀ v, I v → diagnose c.ctx v = .ok none) :
    Claim g m scope [] pending .safe :=
  fromCanonical bound metadata requests full nonempty assumptions
    (inductionSafe bound I initial preserve clean)

theorem byClosure {states} (ok : check g m coverage (closure states) = true) :
    Claim g m scope [] pending .safe :=
  fromCanonical bound metadata requests full nonempty assumptions (finiteSafe ok)

theorem byViolation {tr f} (ok : check g m coverage (trace tr f) = true) :
    Claim g m scope [] pending (.violation tr f) :=
  fromCanonical bound metadata requests full nonempty assumptions (finiteViolation ok)

end
end SourceDraft
