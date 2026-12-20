import InstanceRefLower

namespace F0029.Instance.Case
open _root_.Surface
open Schedule (recordedNames)
open Family.Decl (slot)
open Pipeline.Surface.Tr (refFn)
set_option maxRecDepth 32768
set_option maxHeartbeats 800000
set_option Elab.async false

theorem callerAgreement :
    witness.produced ∧
    Check.defineConsts.run declared = .ok ([],finalState) ∧
    (Check.defineCallable firstCaller.1 none firstCaller.2).run finalState = .ok ((),compared) ∧
    Check.checkModelInfo subject.1 subject.2 true false =
      Ref.continueWith callers.tail compared ∧
    (Instance.requests compared "assumptions").head? = some firstTest.expr ∧
    compared.resAt.get? (slot firstTest.pathSpan) = none ∧
    compared.resAt.get? (slot comparison.left.path) = some (.const comparison.left.name.text) ∧
    refFn compared firstTest.expr = .ok (firstCaller.2,0,firstTest.id.text) ∧
    Ref.answer compared firstTest = .ok (.ok (.bool true)) ∧
    witness.sourceTests.head? = some (.ok (.bool true)) ∧
    witness.coreTests.head? = some (.ok (.bool true)) := by
  have src : witness.sourceTests.head? = some (.ok (.bool true)) := by kernel_rfl
  have keep : compared.model = (start subject.1 file model units).model := by
    change pendingValues.model = _
    unfold pendingValues
    rw [Schedule.frame,assigned.built.frame,definitions.frame]
    rfl
  refine ⟨witness.origin.1,constantPass,callerPass.1,afterCaller,?_,
    (recordedNames freshLog.res comparisonNotes _).trans (by kernel_rfl),
    (recordedNames freshLog.res comparisonNotes _).trans (by kernel_rfl),
    select (ws := comparisonNotes) (by kernel_rfl),intact,src,by rw [witness.tests,src]⟩
  rw [(selection.reads compared keep).assumptions]
  kernel_rfl

-- A second resolution of the correct type still translates. The production
-- checker cannot have returned this log, and its evaluation disagrees.
theorem rejectRedirect :
    compared.tyAt = (callerState redirect).tyAt ∧
    compared.wantAt = (callerState redirect).wantAt ∧
    (∀ q, q ≠ slot comparison.right.path →
      compared.resAt.get? q = (callerState redirect).resAt.get? q) ∧
    compared.resAt.get? (slot comparison.right.path) = some (.const comparison.right.name.text) ∧
    (callerState redirect).resAt.get? (slot comparison.right.path) =
      some (.const comparison.left.name.text) ∧
    (Check.defineCallable firstCaller.1 none firstCaller.2).run finalState ≠
      .ok ((),callerState redirect) ∧
    Ref.answer (callerState redirect) firstTest = .ok (.ok (.bool false)) ∧
    Ref.answer (callerState redirect) firstTest ≠ Ref.answer compared firstTest := by
  have diff : Ref.answer (callerState redirect) firstTest ≠ Ref.answer compared firstTest := by
    rw [intact,redirected]; intro h; cases h
  have same (q) (ne : q ≠ slot comparison.right.path) :
      compared.resAt.get? q = (callerState redirect).resAt.get? q := by
    rw [show compared.resAt.get? q = _ from recordedNames freshLog.res comparisonNotes q,
      show (callerState redirect).resAt.get? q = _ from recordedNames freshLog.res redirect q]
    let earlier := Schedule.names (comparison.before operand proof.after)
    change ((slot comparison.right.path,Check.Res.const comparison.right.name.text)::earlier).lookup q =
      ((slot comparison.right.path,Check.Res.const comparison.left.name.text)::earlier).lookup q
    simp only [List.lookup_cons,beq_eq_false_iff_ne.mpr ne]
  refine ⟨rfl,rfl,same,(recordedNames freshLog.res comparisonNotes _).trans (by kernel_rfl),
    (recordedNames freshLog.res redirect _).trans (by kernel_rfl),?_,redirected,diff⟩
  intro hit
  have eq := (Prod.mk.inj (Except.ok.inj (hit.symm.trans callerPass.1))).2
  exact diff (congrArg (fun s => Ref.answer s firstTest) eq)

#print axioms callerAgreement
#print axioms rejectRedirect
run_cmd Induction.audit ``callerAgreement
run_cmd Induction.audit ``rejectRedirect
end F0029.Instance.Case
