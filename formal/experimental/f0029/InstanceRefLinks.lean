import InstanceRefBodies
import InstanceValues

namespace F0029.Instance
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (bodyLoop Header)
set_option maxHeartbeats 1100000
set_option Elab.async false

-- The remainder of the checker, including failures from later bodies.
def Ref.continueWith (hs : List Header) (s : St) : Except Check.Diag (ModelInfo × St) := do
  let pending : Check.M ModelInfo := do
    let errors ← bodyLoop hs []
    if let some d ← firstError errors then throw d
    let info ← inUnit 0 (lowerModel false)
    if let some d ← firstError (← drainPending) then throw d
    markRecursion
    return info
  let (info,t) ← pending.run s
  return (info,{t with effects := []})

theorem Ref.next {s t : St} {hs : List Header}
    (step : defineCallables.run s = (bodyLoop hs []).run t) :
    Calls.atBodies s = Ref.continueWith hs t := by
  simp only [Calls.atBodies,Family.Decl.bodies,Ref.continueWith,StateT.run_bind,step]
  rfl

variable {g : Graph} {n : String}

def Witness.sourceTests : Witness g n → List TypedTLA.EvalRes
  | .ordinary x => x.source.assumptions
  | .constrained x => x.source.base.assumptions

def Witness.coreTests : Witness g n → List TypedTLA.EvalRes
  | .ordinary x => x.model.assumes.map (x.model.ev (fun _ => none))
  | .constrained x => x.model.assumes.map (x.model.ev (fun _ => none))

theorem Witness.tests (w : Witness g n) : w.coreTests = w.sourceTests := by
  cases w with
  | ordinary x => exact x.assumptions
  | constrained x => exact x.base.assumptions

run_cmd Induction.audit ``Ref.next
run_cmd Induction.audit ``Witness.tests
end F0029.Instance
