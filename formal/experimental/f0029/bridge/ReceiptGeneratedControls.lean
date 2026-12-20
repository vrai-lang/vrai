import ReceiptGenerated

namespace F0029.Bridge.Generated
open Induction.Run Pipeline
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem rejectsPolicy (n : Nat) (pos : 0 < n) :
    ¬ Family.OutcomesAgree {candidate n with deadlock := !(candidate n).deadlock}
        (instanceAtSize n pos).source := by
  intro bad
  have eq : (!(candidate n).deadlock) = (candidate n).deadlock :=
    bad.policy.trans (correspondence n pos).policy.symm
  simp at eq

theorem requiresOccurrences (n : Nat) (pos : 0 < n) {m : Model}
    (ok : Family.OutcomesAgree m (instanceAtSize n pos).source) :
    m.invs.length = (candidate n).invs.length := by
  have eq := (ok.observations (.bool false)).trans
    ((correspondence n pos).observations (.bool false)).symm
  simpa only [List.length_map] using congrArg List.length eq

theorem rejectsErasure (n : Nat) (pos : 0 < n) :
    ¬ Family.OutcomesAgree {candidate n with invs := []} (instanceAtSize n pos).source := by
  intro bad
  have ne : (candidate n).invs.length ≠ 0 := of_decide_eq_true (by kernel_rfl)
  exact ne (requiresOccurrences n pos bad).symm

theorem rejectsExtra (n : Nat) (pos : 0 < n) (e : TypedTLA.Expr) :
    ¬ Family.OutcomesAgree {candidate n with invs := e :: (candidate n).invs}
        (instanceAtSize n pos).source := by
  intro bad
  exact Nat.succ_ne_self _ (requiresOccurrences n pos bad)

#print axioms rejectsPolicy
#print axioms rejectsErasure
#print axioms rejectsExtra
run_cmd Induction.audit ``rejectsPolicy
run_cmd Induction.audit ``rejectsErasure
run_cmd Induction.audit ``rejectsExtra
end F0029.Bridge.Generated
