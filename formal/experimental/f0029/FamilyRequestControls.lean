import FamilyElabSafe

namespace F0029.Induction.Run
open Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

/-- A safe verdict alone cannot detect deletion of the requested predicate
or disabling the deadlock check. Compare the complete observation contract. -/
theorem weakerStillSafe (n : Nat) (pos : 0 < n) :
    Safe {publishModel n with invs := [], deadlock := false} := by
  have h := (productionIff n pos).mpr (sourceSafe n pos)
  refine ⟨h.1,?_⟩
  intro v reachable
  refine ⟨(h.2 v reachable).1,?_,?_⟩
  · intro e member
    cases member
  · intro enabled
    contradiction

theorem alteredRequests (n : Nat) (pos : 0 < n) :
    let src := (instanceAtSize n pos).source
    (¬ Family.OutcomesAgree {publishModel n with invs := []} src) ∧
    (¬ Family.OutcomesAgree {publishModel n with
      invs := [.boolLit true,(goalTm n).e]} src) ∧
    (¬ Family.OutcomesAgree {publishModel n with deadlock := false} src) := by
  have exactList := observationsAgreement n pos (.bool false)
  refine ⟨fun bad => ?_,fun bad => ?_,fun bad => ?_⟩
  · have len := congrArg List.length ((bad.observations _).trans exactList.symm)
    exact Nat.zero_ne_one len
  · have len := congrArg List.length ((bad.observations _).trans exactList.symm)
    exact (by decide : 2 ≠ 1) len
  · have eq := bad.policy.trans (publishAgreement n pos).policy.symm
    exact Bool.false_ne_true eq

#print axioms weakerStillSafe
run_cmd audit ``weakerStillSafe
#print axioms alteredRequests
run_cmd audit ``alteredRequests
end F0029.Induction.Run
