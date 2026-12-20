import FamilyForallTr

namespace F0029.Family.Decl
open _root_.Surface Pipeline.Surface Pipeline.Surface.Tr TypedTLA

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem pred_enter {s : Check.St} {k : String} {S : TypedTLA.Ty} {e p ref}
    (f : _root_.Surface.FnItem)
    (found : refFn s ref = .ok (f,0,k)) (fx : s.effects = [])
    (self : f.selfParam.isSome = true) (params : f.params = [])
    (shape : f.body = .mk [] e p) :
    statePred s S ref =
      trBlockAt 1000 .empty (Pipeline.Model.selfTy S) (nextCx s k f.name.text) .bool [] e := by
  simp only [statePred,statePredIn,found,Bind.bind,Except.bind,statePredFn,shape,
    Cx.checkedState,Cx.bindState,fx,params]
  cases h : f.selfParam with
  | none => rw [h] at self; contradiction
  | some _ => rfl

run_cmd Induction.audit ``pred_enter
end F0029.Family.Decl
