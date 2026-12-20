import FamilyStampSafe
import FamilyStampCases

namespace F0029.Induction.Run
open Machine Family.Decl TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

def sourceBound : Machine.Term :=
  .member (.right (.name "self")) (.range (.int 0) (.int 1))

theorem stampCorrespondence (n : Nat) (pos : 0 < n) (v : Val) :
    let c := instanceAtSize n pos
    let m := familyModel n
    c.source.plan.generated = some sourceBound ∧
    m.ev (Model.env v) stampTest.e = sourceBound.eval n (Source.bind v) ∧
    some (m.ev (Model.env v) (goalTm n).e) =
      (c.source.plan.lookup goalRef).map (fun e => e.eval n (Source.bind v)) := by
  have generated : (instanceAtSize n pos).source.plan.generated = some sourceBound := by kernel_rfl
  obtain ⟨_,offset,_,read,first⟩ := slotAgreement n pos 0 v
  refine ⟨generated,Option.some.inj (first _ generated),?_⟩
  rw [offset,show header.invs[0]? = some goalRef by kernel_rfl] at read
  exact read

def widened : Expr := .mem (.snd (.var "self")) (.rangeSet (.intLit 0) (.intLit 2))

open Family.Template in
theorem rejectBoundChanges :
    let test := fun xs : List Expr => checkPreds machineCfg ["self",domainVar] goalSource
      (xs.map (abstr domainVar (domainAt 2)))
    let g := stampTest.e
    let u := (goalTm 2).e
    test [u] = false ∧ test [u,g] = false ∧ test [g,g,u] = false ∧
      test [g,.boolLit true,u] = false ∧ test [widened,u] = false := by
  decide +kernel

#print axioms rejectBoundChanges
run_cmd audit ``rejectBoundChanges

/-- All these inventories would still hold on the safe reachable states.
Exact agreement also tests inputs outside that reachable set. -/
theorem stampCorruptions :
    let src := (instanceAtSize 2 (by decide)).source
    let m := familyModel 2
    let g := stampTest.e
    let u := (goalTm 2).e
    (¬ Family.OutcomesAgree {m with invs := [u]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [g]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [u,g]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [g,g,u]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [g,u,u]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [g,.boolLit true,u]} src) ∧
    (¬ Family.OutcomesAgree {m with invs := [widened,u]} src) := by
  have reject (xs : List Expr)
      (wrong : xs.map ((familyModel 2).ev (Model.env (waitingAt 2))) ≠
        [.ok (.bool false),.ok (.bool true)]) :
      ¬ Family.OutcomesAgree {familyModel 2 with invs := xs}
        (instanceAtSize 2 (by decide)).source := by
    intro bad
    have right := (familyAgreement 2 (by decide)).observations (waitingAt 2)
    exact wrong ((bad.observations _).trans (right.symm.trans stampReadings.2.2.1))
  refine ⟨reject _ ?_,reject _ ?_,reject _ ?_,reject _ ?_,reject _ ?_,reject _ ?_,reject _ ?_⟩
  all_goals exact of_decide_eq_true (by kernel_rfl)

#print axioms stampCorrespondence
run_cmd audit ``stampCorrespondence
#print axioms stampCorruptions
run_cmd audit ``stampCorruptions
end F0029.Induction.Run
