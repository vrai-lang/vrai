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

#print axioms blocked
#print axioms ordered
#print axioms mixed
#print axioms partialMap
run_cmd audit ``blocked
run_cmd audit ``ordered
run_cmd audit ``mixed
run_cmd audit ``partialMap
end F0029.Induction.Run.Withdraw
