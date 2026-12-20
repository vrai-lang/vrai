import FamilyTranslated
import FamilyPairGoal

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

theorem goalSelf : goalEnv "self" = some mapShape := by kernel_rfl

def consistentTm := Tm.not (Tm.and
  (Tm.eq (readAt goalSelf goalLeft) aborted) (Tm.eq (readAt goalSelf goalRight) committed))
def goalTm := pairGoal consistentTm

variable {s : Check.St} {xs : List Ident} {n : Nat}

theorem pairTest (r : Ready (secondCx s) xs) :
    Family.Decl.Term (secondCx s) 992 goalParts.2.2 consistentTm := by
  unfold consistentTm readAt
  refine not_term r ?_
  refine and_term r ?_ ?_ ?_
  · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
  · refine equal_term r ?_ rfl ?_ ?_
    · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
    · refine index_term r ?_ ?_
      · exact getMap r (by kernel_rfl) (by kernel_rfl) rfl goalSelf
      · exact local_term r (by kernel_rfl) (by kernel_rfl) goalLeft
    · exact four_tag (i := 3) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl
  · refine equal_term r ?_ rfl ?_ ?_
    · exact Binary.mk (noBits r (by kernel_rfl)) (noBits r (by kernel_rfl))
    · refine index_term r ?_ ?_
      · exact getMap r (by kernel_rfl) (by kernel_rfl) rfl goalSelf
      · exact local_term r (by kernel_rfl) (by kernel_rfl) goalRight
    · exact four_tag (i := 2) r (by kernel_rfl) (declTags _) (by kernel_rfl) rfl

theorem atGoal (r : Ready (goalCx s) (labels n)) :
    statePred s stateShape goalRef.expr = .ok (goalTm n) :=
  atPair r pairTest

#print axioms pairTest
run_cmd audit ``pairTest
#print axioms atGoal
run_cmd audit ``atGoal
end F0029.Induction.Run
