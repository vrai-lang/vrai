import FamilyPreparedTerms

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open TypedTLA

variable {s : Check.St} {xs : List Ident}

theorem selfBound : SelfEnv "self" = some recordShape := by kernel_rfl
def idle := Tm.eq (phase selfBound) tmInit

theorem abortGuard (r : Ready (abortTM.cx s) xs) :
    Family.Decl.Term (abortTM.cx s) 992 abortTM.guard idle := by
  recordExpr r selfBound

theorem receiveSelf : receive.env "self" = some recordShape := by kernel_rfl
theorem receiveArg : receive.env receive.param = some .atom := by kernel_rfl
def receiveTest := Tm.and (Tm.eq (phase receiveSelf) tmInit)
  (Tm.mem (vote (variableAt receiveArg)) (messages receiveSelf))

theorem receiveGuard (r : Ready (receive.cx s) xs) :
    Family.Decl.Term (receive.cx s) 985 receive.g.guard receiveTest := by
  recordExpr r receiveSelf

theorem prepareRMSelf : prepareRM.env "self" = some recordShape := by kernel_rfl
theorem prepareRMArg : prepareRM.env prepareRM.param = some .atom := by kernel_rfl
def prepareRMTest := Tm.eq (Tm.mapIdx (rmMap prepareRMSelf) (variableAt prepareRMArg)) working

theorem prepareRMGuard (r : Ready (prepareRM.cx s) xs) :
    Family.Decl.Term (prepareRM.cx s) 985 prepareRM.g.guard prepareRMTest := by
  recordExpr r prepareRMSelf

theorem chooseRMSelf : chooseRM.env "self" = some recordShape := by kernel_rfl
theorem chooseRMArg : chooseRM.env chooseRM.param = some .atom := by kernel_rfl
def chooseRMTest := Tm.eq (Tm.mapIdx (rmMap chooseRMSelf) (variableAt chooseRMArg)) working

theorem chooseRMGuard (r : Ready (chooseRM.cx s) xs) :
    Family.Decl.Term (chooseRM.cx s) 985 chooseRM.g.guard chooseRMTest := by
  recordExpr r chooseRMSelf

theorem commitRMSelf : commitRM.env "self" = some recordShape := by kernel_rfl
theorem commitRMArg : commitRM.env commitRM.param = some .atom := by kernel_rfl
def commitRMTest := Tm.mem commitMsg (messages commitRMSelf)

theorem commitRMGuard (r : Ready (commitRM.cx s) xs) :
    Family.Decl.Term (commitRM.cx s) 985 commitRM.g.guard commitRMTest := by
  recordExpr r commitRMSelf

theorem abortRMSelf : abortRM.env "self" = some recordShape := by kernel_rfl
theorem abortRMArg : abortRM.env abortRM.param = some .atom := by kernel_rfl
def abortRMTest := Tm.mem abortMsg (messages abortRMSelf)

theorem abortRMGuard (r : Ready (abortRM.cx s) xs) :
    Family.Decl.Term (abortRM.cx s) 985 abortRM.g.guard abortRMTest := by
  recordExpr r abortRMSelf

#print axioms abortGuard
run_cmd audit ``abortGuard
#print axioms receiveGuard
run_cmd audit ``receiveGuard
#print axioms prepareRMGuard
run_cmd audit ``prepareRMGuard
#print axioms chooseRMGuard
run_cmd audit ``chooseRMGuard
#print axioms commitRMGuard
run_cmd audit ``commitRMGuard
#print axioms abortRMGuard
run_cmd audit ``abortRMGuard
end F0029.Induction.Run
