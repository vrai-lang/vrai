import RustSearchActions
import FamilyInvoke

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check
open Pipeline.Surface.Tr.Fragment (headerKey)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
set_option cbv.maxSteps 280000
attribute [local cbv_opaque] String.hash Std.HashMap.toList
attribute [local cbv_eval] exprBodyAt.eq_def stepAt.eq_def stepBranchAt.eq_def
  bindersAt.eq_def actionCallAt.eq_def callArgsAt.eq_def

def methodKeyOf (h : Header) := headerKey (h.1,h.2.2)

def dispatchPlan (r : Bool) : Option (Nat × String × List String) := do
  let caller ← (following r).head?
  let owner ← caller.1
  let .def_ id ← (atBodies r).2.names.get? owner.text | none
  return (id,methodKeyOf caller,(actions r).map methodKeyOf)

def emitted (s : St) (id : Nat) (caller : String) (targets : List String) : St :=
  let first := Family.Decl.capture s
  Family.Decl.putLog s <| targets.foldl
    (fun l name => (l.ensure id).edge caller name true) first

def chosenPlan := (dispatchPlan false).get (by cbv)

def dispatched := emitted before chosenPlan.1 chosenPlan.2.1 chosenPlan.2.2

theorem sent : calls ((following false).take 1) before = some dispatched := by cbv

def predicates (r : Bool) := (following r).drop 1

theorem afterDispatch {t} (rest : Bodies (predicates false) dispatched t) :
    Bodies (atBodies false).1 before t := by
  apply afterActions
  have done := callsContinue sent rest
  unfold predicates at done
  rw [List.take_append_drop] at done
  exact done

#print axioms afterDispatch
run_cmd Induction.audit ``afterDispatch

end F0029.RustSearch.Kernel
