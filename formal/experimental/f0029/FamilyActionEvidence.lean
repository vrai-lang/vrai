import ParametricInput

/-! The every-size step from the selected graph. Keep the recording checker
and its translation out of this build, even when their modules are installed. -/

namespace F0029.Induction.Run
open Machine Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

run_cmd
  for name in [`Surface.Check.St, `Pipeline.Surface.Tr.stepActOf] do
    if (← Lean.getEnv).contains name then
      throwError "unexpected production dependency in the evidence build: {name}"

/-- This pilot takes the raw request, without an added inductive list. -/
theorem evidenceAnchor :
    request = raw ∧ graphAt header.labels.length = raw.1 ∧ 0 < header.labels.length := by
  refine ⟨by kernel_rfl,original,of_decide_eq_true (by kernel_rfl)⟩

/-- The only inputs are the resolved evidence of the selected action and the size. -/
def emittedNext (n : Nat) := checked.proof.next.emit n

/-- The generated action is exactly the one in the checked model at this size.
Typing and preservation include inputs outside the invariant. -/
theorem evidenceStep (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    let S := c.source.plan.state.core
    produce (graphAt n) raw.2 = some c ∧
    c.model.next = emittedNext n ∧
    HasActionTypeM .empty (Model.selfTy S) (emittedNext n) S ∧
    ∀ v, evalActionM machineCfg (Model.env v) (emittedNext n) = c.source.successors v := by
  let c := instanceAtSize n pos
  have same : c.model.next = emittedNext n := by
    change checked.proof.next.emit (instanceAtSize n pos).source.size = _
    rw [instanceSize]
    rfl
  refine ⟨admitted n pos,same,?_,?_⟩
  · rw [← same]
    exact c.typed.next
  · rw [← same]
    exact c.successors

#print axioms evidenceAnchor
run_cmd audit ``evidenceAnchor
#print axioms evidenceStep
run_cmd audit ``evidenceStep
end F0029.Induction.Run
