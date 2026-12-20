import FamilyPreparedStep
import FamilyPairGoal

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

theorem goalSelf : goalEnv "self" = some recordShape := by kernel_rfl

def consistentTm := Tm.not (Tm.and
  (Tm.eq (Tm.mapIdx (rmMap goalSelf) (variableAt goalLeft)) aborted)
  (Tm.eq (Tm.mapIdx (rmMap goalSelf) (variableAt goalRight)) committed))
def goalTm := pairGoal consistentTm

variable {s : Check.St} {xs : List Ident} {n : Nat}

theorem pairTest (r : Ready (secondCx s) xs) :
    Family.Decl.Term (secondCx s) 992 goalParts.2.2 consistentTm := by
  recordExpr r goalSelf

theorem atGoal (r : Ready (goalCx s) (labels n)) :
    statePred s stateShape goalRef.expr = .ok (goalTm n) :=
  atPair r pairTest

#print axioms pairTest
run_cmd audit ``pairTest
#print axioms atGoal
run_cmd audit ``atGoal
end F0029.Induction.Run
