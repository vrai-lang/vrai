import FamilyPreparedObservations

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

def srcManager := match checked.proof.next.emit 0 with
  | .any [_,.any [_,.oneOf _ _ a]] => a
  | a => a

def srcAbort := match checked.proof.next.emit 0 with
  | .any [_,.any [a,_]] => a
  | a => a

def srcYes := match checked.proof.next.emit 0 with
  | .any [a,_] => a
  | a => a

def srcCommit (d : Expr) := match srcYes with
  | .req (.and e (.forallIn x _ b)) a => Action.req (.and e (.forallIn x d b)) a
  | a => a

theorem sourceShape (n : Nat) :
    checked.proof.next.emit n =
      .any [srcCommit (Machine.atoms (List.range n)),.any [srcAbort,
        .oneOf "rm" (Machine.atoms (List.range n)) srcManager]] := by kernel_rfl

def managers : Action := .any [
  (receive.wrap receiveAction).a,(prepareRM.wrap prepareRMAction).a,
  (chooseRM.wrap chooseRMAction).a,(commitRM.wrap commitRMAction).a,
  (abortRM.wrap abortRMAction).a]

def srcArm (i : Nat) :=
  match srcManager with
  | .any [a,.any [b,.any [c,.any [d,e]]]] => [a,b,c,d,e][i]?.getD a
  | a => a

theorem managerShape :
    srcManager = .any [srcArm 0,.any [srcArm 1,.any [srcArm 2,.any [srcArm 3,srcArm 4]]]] := by
  kernel_rfl

theorem managerAgreement (v w : Val) :
    evalActionM machineCfg ((Model.env v).extend actorVar w) managers =
    evalActionM machineCfg ((Model.env v).extend "rm" w) srcManager := by
  rw [managerShape]
  unfold managers
  refine split_outcomes ?_ (split_outcomes ?_ (split_outcomes ?_ (either_outcomes ?_ ?_)))
  all_goals kernel_rfl

#print axioms sourceShape
run_cmd audit ``sourceShape
#print axioms managerAgreement
run_cmd audit ``managerAgreement
end F0029.Induction.Run
