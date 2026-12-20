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

-- Compare each corruption with the independent interpreter, using the
-- same full list-and-fault equality as the semantic clause of evidenceStep.
private def Agrees (f : Val → List Val × Bool) : Prop := ∀ v, f v = checked.source.successors v

private theorem reject (f : Val → List Val × Bool) (v : Val)
    (different : f v ≠ run checked.model.next v) : ¬ Agrees f :=
  fun h => different ((h v).trans (checked.successors v).symm)

-- Preserve the emitted worker choice and both call bindings.
private def atGuard (change : Expr → Action → Action) : Action → Action
  | .oneOf x d a => .oneOf x d (atGuard change a)
  | .letAct x e a => .letAct x e (atGuard change a)
  | .req p a => change p a
  | a => a

private def loseNegation : Expr → Expr
  | .or (.and p (.not member)) q => .or (.and p member) q
  | p => p

theorem rejectGuard :
    ¬ Agrees (run (atGuard (fun _ a => a) checked.model.next)) ∧
    ¬ Agrees (run (atGuard (fun p a => .req (loseNegation p) a) checked.model.next)) := by
  exact ⟨reject _ (state sent waiting [.atom 1]) (by decide +kernel),
    reject _ start (by decide +kernel)⟩

-- Suppressing the write still returns two results at the initial state.
private def noWrite := atGuard (fun p _ => .req p (.ret (.var "self"))) checked.model.next

theorem rejectWrite :
    run noWrite start = ([start,start],false) ∧ ¬ Agrees (run noWrite) :=
  ⟨by kernel_rfl, reject _ start (by decide +kernel)⟩

theorem rejectOrder :
    ¬ Agrees (fun v => let r := run checked.model.next v; (r.1.reverse,r.2)) :=
  reject _ start (by decide +kernel)

theorem rejectMultiplicity :
    ¬ Agrees (fun v => let r := run checked.model.next v; (r.1.eraseDups,r.2)) ∧
    ¬ Agrees (run (.any [checked.model.next, checked.model.next])) :=
  ⟨reject _ done (by decide +kernel), reject _ start (by decide +kernel)⟩

-- Dropping worker 1 loses just the fault at the partial input.
theorem rejectCarrier :
    run (checked.proof.next.emit 1) (row waiting) = ([row sent],false) ∧
    ¬ Agrees (run (checked.proof.next.emit 1)) :=
  ⟨by kernel_rfl, reject _ (row waiting) (by decide +kernel)⟩

#print axioms rejectGuard
#print axioms rejectWrite
#print axioms rejectOrder
#print axioms rejectMultiplicity
#print axioms rejectCarrier
run_cmd audit ``rejectGuard
run_cmd audit ``rejectWrite
run_cmd audit ``rejectOrder
run_cmd audit ``rejectMultiplicity
run_cmd audit ``rejectCarrier

-- Generating a faithful action is consistent with a reachable violation.
-- The first update leaves the set empty, falsifying the sole recorded request.
theorem oneStepViolation :
    checked.source.frame.header.invs.map Frame.Ref.key = [("State","recorded")] ∧
    checked.source.observations start = [.ok (.bool true)] ∧
    checked.model.Init start ∧ checked.model.Next start first ∧
    checked.source.observations first = [.ok (.bool false)] ∧ ¬ Safe checked.model := by
  have init : checked.model.Init start := by
    rw [checked.starts]
    unfold Source.starts
    rw [anchor.2.2.2.2.1]
    exact .head _
  have step : checked.model.Next start first := by
    change first ∈ (run checked.model.next start).1
    rw [anchor.2.2.2.2.2]
    exact .head _
  have bad : checked.source.observations first = [.ok (.bool false)] := by kernel_rfl
  refine ⟨by kernel_rfl, by kernel_rfl, init, step, bad, fun safe => ?_⟩
  have reach : Reachable checked.model.Init checked.model.Next first :=
    .step (.init init) (.inl step)
  have holds := (checked.holds first).mp (safe.2 first reach).2.1
  rw [bad] at holds
  have impossible := holds _ (.head _)
  contradiction

#print axioms oneStepViolation
run_cmd audit ``oneStepViolation

#print axioms anchor
#print axioms guardCases
run_cmd audit ``anchor
run_cmd audit ``guardCases
end F0029.Induction.Run.Holdout
