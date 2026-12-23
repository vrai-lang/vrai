import SourceStatement
import FiniteCheck

namespace SourceDraft
open SourceSem Frontend.Finite

def graphResult (g : Surface.Graph) (m : String) : Outcome → Prop
  | .safe => SemSystemV2.Safe g m
  | .violation tr f => SemSystemV2.Violation g m tr f

-- Induction supplies graphResult.safe directly. Replay supplies the same
-- proposition or the exact trace and failure through checkedGraph.
theorem fromGraph {g m scope pending p d c xs out}
    (prepare : F0.Loading.prepare g m = .ok p)
    (source : p.source = g)
    (metadata : Scope.omitted scope = omitted p)
    (requests : pending = p.pending)
    (full : scope = .Full → p.view.graph = p.canonical ∧ pending = [])
    (lower : SemSystemV2.lower p.view.graph m = some d)
    (ready : load d m = .ready c xs)
    (nonempty : xs ≠ [])
    (assumptions : checkAssumptions c c.frame.assumptions = none)
    (result : graphResult p.view.graph m out) : Claim g m scope [] pending out := by
  refine ⟨⟨p,c,xs,[]⟩,?_,source,metadata,requests,rfl,full,nonempty,assumptions,?_⟩
  · simp [v2,prepare,lower,ready]
  change Verdict c xs [] out
  cases out with
  | safe =>
    have h := (SemSystemV2.safe_iff lower).mp result
    unfold Safe at h
    rw [ready] at h
    exact h
  | violation tr f =>
    have h := (SemSystemV2.violation_iff lower tr f).mp result
    unfold Violation at h
    rw [ready] at h
    cases tr with
    | nil => exact False.elim h
    | cons v vs => exact ⟨h.1,Or.inl rfl,h.2⟩

def outcome (w : Witness) : Outcome :=
  match w.failure with
  | none => .safe
  | some f => .violation w.states f

theorem checkedGraph {g m w p} (read : Frontend.Integrated.read g m = .ok p)
    (ok : verify g m w) : graphResult p.graph m (outcome w) := by
  obtain ⟨l,a,q,hl,ha,hq,_,_,_,result⟩ := sound ok
  have eq : Frontend.Integrated.read g m = .ok q := by
    simp [Frontend.Integrated.read,Frontend.pipeline,Frontend.compose,Bind.bind,Except.bind,hl,ha,hq]
  rw [read] at eq
  cases eq
  unfold outcome
  split at result <;> simp_all only [graphResult]

end SourceDraft
