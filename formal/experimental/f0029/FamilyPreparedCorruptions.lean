import FamilyPreparedControls

namespace F0029.Induction.Run

set_option maxRecDepth 32768
set_option maxHeartbeats 1200000
set_option Elab.async false

open Machine Family.Decl TypedTLA Pipeline

namespace Control

/-- Remove all_prepared, exchange it with consistent, insert a second copy,
or redirect its slot to decision without changing the list length. -/
theorem occurrenceCorruptions :
    let src := (instanceAtSize 3 (by decide)).source
    let m := familyModel 3
    let c := (goalTm 3).e
    let p := (preparedTm 3).e
    let d := decisionTm.e
    let v := (votesTm 3).e
    (¬ Family.OutcomesAgree {m with invs := [c,d,v]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [p,c,d,v]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [c,p,p,d,v]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [c,d,d,v]} src) := by
  have reject (xs : List Expr)
      (wrong : xs.map ((familyModel 3).ev (Model.env prematureState)) ≠
        [.ok (.bool true),.ok (.bool false),.ok (.bool true),.ok (.bool true)]) :
      ¬ Family.OutcomesAgree {familyModel 3 with invs := xs}
        (instanceAtSize 3 (by decide)).source := by
    intro bad
    have right := (familyAgreement 3 (by decide)).observations prematureState
    exact wrong ((bad.observations _).trans (right.symm.trans prematureReadings.2.1))
  refine ⟨reject _ ?_,reject _ ?_,reject _ ?_,reject _ ?_⟩
  all_goals exact of_decide_eq_true (by kernel_rfl)

/-- Keep the abort decision and its guard, but post Commit. -/
def wrongAbort := Surface.Tr.Ta.req idle (Surface.Tr.Ta.ret ((decide false commitMsg).cast recordState))
def wrongMessage := {familyModel 3 with next :=
  (schedule 3 (yesAction 3) wrongAbort receiveAction prepareRMAction chooseRMAction
    commitRMAction abortRMAction).a}

open Family.Template in
theorem rejectTemplates :
    let test := fun xs : List Expr => checkPreds machineCfg ["self",domainVar] goalSource
      (xs.map (abstr domainVar (domainAt 3)))
    let c := (goalTm 3).e
    let p := (preparedTm 3).e
    let d := decisionTm.e
    let v := (votesTm 3).e
    test [c,p,d,v] = true ∧ test [c,d,v] = false ∧ test [p,c,d,v] = false ∧
      test [c,p,p,d,v] = false ∧ test [c,d,d,v] = false ∧
      checkAction machineCfg ["self",domainVar] stepSource
        (abstrA domainVar (domainAt 3) wrongMessage.next) = false := by
  decide +kernel

#print axioms rejectTemplates
run_cmd audit ``rejectTemplates

def firstDecision (xs : List Val) :=
  xs.head?.map fun v => (familyModel 3).ev (Model.env v) decisionTm.e

theorem messageCorruption :
    let good := successors (starting 3)
    let bad := wrongMessage.evA (Model.env (starting 3)) wrongMessage.next
    bad.1.length = good.1.length ∧ bad.2 = false ∧
    firstDecision good.1 = some (.ok (.bool true)) ∧
    firstDecision bad.1 = some (.ok (.bool false)) ∧
    ¬ Family.OutcomesAgree wrongMessage (instanceAtSize 3 (by decide)).source := by
  intro good bad
  have yes : firstDecision good.1 = some (.ok (.bool true)) := by kernel_rfl
  have no : firstDecision bad.1 = some (.ok (.bool false)) := by kernel_rfl
  refine ⟨by kernel_rfl,by kernel_rfl,yes,no,?_⟩
  intro agree
  have same : bad = good := (agree.successors _).trans
    ((familyAgreement 3 (by decide)).successors (starting 3)).symm
  rw [same,yes] at no
  contradiction

theorem policyCorruption :
    ¬ Family.OutcomesAgree {familyModel 3 with deadlock := false}
      (instanceAtSize 3 (by decide)).source := by
  intro bad
  have same : false = header.deadlock := bad.policy.trans (familyAgreement 3 (by decide)).policy.symm
  rw [preparedRequests.2.2] at same
  contradiction

end Control

#print axioms Control.occurrenceCorruptions
run_cmd audit ``Control.occurrenceCorruptions
#print axioms Control.messageCorruption
run_cmd audit ``Control.messageCorruption
#print axioms Control.policyCorruption
run_cmd audit ``Control.policyCorruption
end F0029.Induction.Run
