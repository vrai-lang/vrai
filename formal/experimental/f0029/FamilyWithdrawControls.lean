import FamilyActionEvidence

/-! Development fixture only. No blind trial imports these observations. -/

namespace F0029.Induction.Run.Withdraw
open Machine Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

private def waiting := Val.inl (.bool false)
private def sent := Val.inr (.bool false)
private def state (a b : Val) (xs : List Val) : Val :=
  .pair (.map [(.atom 0,a),(.atom 1,b)]) (.set xs)
private def both : List Val := [.atom 0,.atom 1]
private def row (a : Val) : Val := .pair (.map [(.atom 0,a)]) (.set [.atom 0])
private def run (v : Val) := evalActionM machineCfg (Model.env v) (emittedNext 2)

theorem blocked :
    header.labels.length = 2 ∧ checked.source.frame.header.deadlock = true ∧
    checked.source.initial = ([state waiting waiting []],false) ∧
    run (state waiting waiting []) = ([],false) :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem ordered :
    run (state sent sent both) =
      ([state waiting sent both, state sent waiting both],false) := by kernel_rfl

-- Worker 1 is enabled even though the state violates recorded.
theorem mixed :
    checked.source.observations (state waiting sent []) = [.ok (.bool false)] ∧
    run (state waiting sent []) = ([state waiting waiting []],false) :=
  ⟨by kernel_rfl,by kernel_rfl⟩

-- The absent second row faults without losing the first worker's result.
theorem partialMap : run (row sent) = ([row waiting],true) := by kernel_rfl

-- Use the exact semantic clause of evidenceStep as the rejection criterion.
private def Agrees (f : Val → List Val × Bool) : Prop :=
  ∀ v, f v = (instanceAtSize 2 (by decide)).source.successors v

private theorem reject (f : Val → List Val × Bool) (v : Val) (diff : f v ≠ run v) :
    ¬ Agrees f := fun h => diff ((h v).trans ((evidenceStep 2 (by decide)).2.2.2 v).symm)

private def skipGuard : Action → Action
  | .oneOf x d a => .oneOf x d (skipGuard a)
  | .letAct x e a => .letAct x e (skipGuard a)
  | .req _ a => a
  | a => a

theorem rejectMissingGuard :
    ¬ Agrees (fun v => evalActionM machineCfg (Model.env v) (skipGuard (emittedNext 2))) := by
  apply reject _ (state waiting waiting [])
  decide +kernel

theorem rejectReverse : ¬ Agrees (fun v => ((run v).1.reverse, (run v).2)) := by
  apply reject _ (state sent sent both)
  decide +kernel

theorem rejectDuplicate :
    ¬ Agrees (fun v => evalActionM machineCfg (Model.env v)
      (.any [emittedNext 2, emittedNext 2])) := by
  apply reject _ (state waiting sent [])
  decide +kernel

-- Reusing the one-worker action on a partial table at size two loses just the fault.
theorem rejectWrongSize :
    evalActionM machineCfg (Model.env (row sent)) (emittedNext 1) = ([row waiting],false) ∧
    ¬ Agrees (fun v => evalActionM machineCfg (Model.env v) (emittedNext 1)) := by
  refine ⟨by kernel_rfl, reject _ (row sent) ?_⟩
  decide +kernel

#print axioms rejectMissingGuard
run_cmd audit ``rejectMissingGuard
#print axioms rejectReverse
#print axioms rejectDuplicate
#print axioms rejectWrongSize
run_cmd audit ``rejectReverse
run_cmd audit ``rejectDuplicate
run_cmd audit ``rejectWrongSize
#print axioms blocked
#print axioms ordered
#print axioms mixed
#print axioms partialMap
run_cmd audit ``blocked
run_cmd audit ``ordered
run_cmd audit ``mixed
run_cmd audit ``partialMap
end F0029.Induction.Run.Withdraw
