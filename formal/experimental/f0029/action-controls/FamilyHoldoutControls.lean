import InductionSelect

/-! Separate post-disclosure checks, using only the sealed graph at the anchor. -/
namespace F0029.Induction.Run.Holdout
open Machine Pipeline TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

private def waiting := Val.inl (.bool false)
private def sent := Val.inr (.bool false)
private def state (a b : Val) (xs : List Val) : Val :=
  .pair (.map [(.atom 0,a),(.atom 1,b)]) (.set xs)
private def start := state waiting waiting []
private def first := state sent waiting []
private def second := state waiting sent []
private def done := state sent sent [.atom 0,.atom 1]
private def row (a : Val) : Val := .pair (.map [(.atom 0,a)]) (.set [])
private def run (a : Action) (v : Val) := evalActionM machineCfg (Model.env v) a

theorem anchor :
    request = raw ∧ raw.2 = "workers" ∧ checked.source.size = 2 ∧
    checked.model.next = checked.proof.next.emit 2 ∧
    checked.source.initial = ([start], false) ∧
    run checked.model.next start = ([first,second], false) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

-- Mismatched membership blocks both workers. Matching Sent workers stutter twice.
theorem guardCases :
    run checked.model.next (state sent waiting [.atom 1]) = ([],false) ∧
    run checked.model.next done = ([done,done],false) ∧
    run checked.model.next first = ([state sent sent []],false) ∧
    run checked.model.next (row waiting) = ([row sent],true) :=
  ⟨by kernel_rfl, by kernel_rfl, by kernel_rfl, by kernel_rfl⟩

#print axioms anchor
#print axioms guardCases
run_cmd audit ``anchor
run_cmd audit ``guardCases
end F0029.Induction.Run.Holdout
