import FamilyPreparedDecisions

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000
set_option Elab.async false

open TypedTLA
variable {s : Check.St} {xs : List Ident}

def advance {Γ x} (v : Γ "self" = some recordShape) (k : Γ x = some .atom)
    (t : Tm .empty Γ tagTy) := Tm.mapUpdate (rmMap v) (variableAt k) t

def receiveValue :=
  pack (rmMap receiveSelf) (phase receiveSelf)
    (Tm.setUnion (ballots receiveSelf) (setLit .atom [variableAt receiveArg]))
    (messages receiveSelf)
def receiveAction := Ta.req receiveTest (Ta.ret (receiveValue.cast recordState))

theorem receiveTranslated (r : Ready (receive.cx s) xs) :
    BlockAct (receive.cx s) 987 receive.g.body receiveAction := by
  refine guarded_return (d := 984) recordState ((receiveGuard r).expect rfl) ?_
  recordWrites r receiveSelf

def prepareRMValue :=
  pack (advance prepareRMSelf prepareRMArg prepared) (phase prepareRMSelf)
    (ballots prepareRMSelf) (postMessage prepareRMSelf (vote (variableAt prepareRMArg)))
def prepareRMAction := Ta.req prepareRMTest (Ta.ret (prepareRMValue.cast recordState))

theorem prepareRMTranslated (r : Ready (prepareRM.cx s) xs) :
    BlockAct (prepareRM.cx s) 987 prepareRM.g.body prepareRMAction := by
  refine guarded_return (d := 984) recordState ((prepareRMGuard r).expect rfl) ?_
  recordWrites r prepareRMSelf

def chooseRMValue :=
  pack (advance chooseRMSelf chooseRMArg aborted) (phase chooseRMSelf)
    (ballots chooseRMSelf) (messages chooseRMSelf)
def chooseRMAction := Ta.req chooseRMTest (Ta.ret (chooseRMValue.cast recordState))

theorem chooseRMTranslated (r : Ready (chooseRM.cx s) xs) :
    BlockAct (chooseRM.cx s) 987 chooseRM.g.body chooseRMAction := by
  refine guarded_return (d := 984) recordState ((chooseRMGuard r).expect rfl) ?_
  recordWrites r chooseRMSelf

def commitRMValue :=
  pack (advance commitRMSelf commitRMArg committed) (phase commitRMSelf)
    (ballots commitRMSelf) (messages commitRMSelf)
def commitRMAction := Ta.req commitRMTest (Ta.ret (commitRMValue.cast recordState))

theorem commitRMTranslated (r : Ready (commitRM.cx s) xs) :
    BlockAct (commitRM.cx s) 987 commitRM.g.body commitRMAction := by
  refine guarded_return (d := 984) recordState ((commitRMGuard r).expect rfl) ?_
  recordWrites r commitRMSelf

def abortRMValue :=
  pack (advance abortRMSelf abortRMArg aborted) (phase abortRMSelf)
    (ballots abortRMSelf) (messages abortRMSelf)
def abortRMAction := Ta.req abortRMTest (Ta.ret (abortRMValue.cast recordState))

theorem abortRMTranslated (r : Ready (abortRM.cx s) xs) :
    BlockAct (abortRM.cx s) 987 abortRM.g.body abortRMAction := by
  refine guarded_return (d := 984) recordState ((abortRMGuard r).expect rfl) ?_
  recordWrites r abortRMSelf

#print axioms receiveTranslated
run_cmd audit ``receiveTranslated
#print axioms prepareRMTranslated
run_cmd audit ``prepareRMTranslated
#print axioms chooseRMTranslated
run_cmd audit ``chooseRMTranslated
#print axioms commitRMTranslated
run_cmd audit ``commitRMTranslated
#print axioms abortRMTranslated
run_cmd audit ``abortRMTranslated
end F0029.Induction.Run
