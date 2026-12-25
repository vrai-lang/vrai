import Integrated
import TupleEnumProof
import SemSystemV2

namespace TupleProof.Dispatch

-- Bind the original dispatch proof to exactly the V2 lowering, including spans.
theorem promote {g m} (hit : (read g m).isSome)
    (same : SemSystemV2.lower g m = some ((read g m).get hit).graph)
    (proof : Safety g m) : SemSystemV2.Safe g m := by
  obtain ⟨i,_,_,eq,_,_,safe⟩ := proof
  have h := Option.some.inj ((Option.some_get hit).trans eq)
  cases h
  exact (SemSystemV2.safe_iff same).mpr safe

end TupleProof.Dispatch

namespace Frontend.Integrated

theorem establishV2 (g m) (ok : (read g m).toOption.isSome)
    (same : SemSystemV2.lower (graph g m) m = some (graph g m))
    (proof : SourceSem.Safe (graph g m) m) :
    ∃ p, read g m = .ok p ∧ SemSystemV2.Safe p.graph m := by
  have h := (SemSystemV2.safe_iff same).mpr proof
  unfold graph at h
  cases e : read g m with
  | error err => simp [e, Except.toOption] at ok
  | ok p => exact ⟨p,rfl,by simpa [e, Except.toOption] using h⟩

end Frontend.Integrated
