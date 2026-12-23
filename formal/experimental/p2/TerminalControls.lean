import Terminal
import ScalarControls

namespace B1.V1.Receiver.Terminal.Controls
open Surface F0029 Extension.Controls

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

def strict : Scope.Invocation := ⟨"mc",Scope.engineFlags.map (·,"") ++ [("model","mc")]⟩

theorem original : ((admit graph strict).any fun r =>
    r.actions.map (·.name.text) == ["init","producer_step","consumer_step","next"] &&
    r.calls.map (·.call) == [⟨926,946⟩,⟨948,968⟩] &&
    r.calls.map (·.receiver) == [⟨926,930⟩,⟨948,952⟩] &&
    r.calls.map (·.helper.target) == [1,2] &&
    r.calls.map (·.member.text) == ["producer_step","consumer_step"]) = true := by decide +kernel

theorem loaded : (match SourceSem.load graph "mc" with
    | .ready _ [_] => true
    | _ => false) = true := by decide +kernel

-- Compare the actual checked machine tree, including both guards and updates.
theorem expanded : ∃ c, Machine.produce graph "mc" = some c ∧
    ∃ p q, c.source.plan.helpers = [p,q] ∧
      p.key = "producer_step" ∧ q.key = "consumer_step" ∧
      p.params = [] ∧ q.params = [] ∧ c.source.plan.next = .either p.body q.body := by
  let c := (Machine.produce graph "mc").get (by decide +kernel)
  let hs := c.source.plan.helpers
  refine ⟨c,?_,hs[0]'(by decide +kernel),hs[1]'(by decide +kernel),?_,?_,?_,?_,?_,?_⟩
  all_goals try unfold hs
  all_goals unfold c <;> rfl'

private def probes : Option Bool := do
  let r ← admit graph strict
  let [p,q] := r.calls | none
  let hs := [q.helper,p.helper]
  let arm := fun (i : Invocation) =>
    Expr.mk (.method (.mk .selfValue i.receiver) i.member []) i.call
  let calls ← [arm q,arm p,arm q].mapM (resolve hs)
  return calls.map (·.helper.target) == [2,1,2] &&
    (resolve [p.helper,p.helper] (arm p)).isNone &&
    (resolve [p.helper] (arm q)).isNone &&
    (resolve hs (.mk (.method (.mk .selfValue default) p.member
      [.mk none (.mk (.int 1) default)]) default)).isNone &&
    (resolve hs (.mk (.method (.mk (.int 0) default) p.member []) default)).isNone &&
    (resolve hs (.mk (.block p.helper.decl.body) default)).isNone

example : probes = some true := by decide +kernel
#print axioms expanded
#print axioms loaded

#print axioms expand
#print axioms original
end B1.V1.Receiver.Terminal.Controls
