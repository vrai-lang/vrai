import RustSearchDispatch

namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
set_option cbv.maxSteps 280000
set_option pp.maxSteps 420
attribute [local cbv_opaque] String.hash Std.HashMap.toList
theorem boolBody (body : Block) : fnBlock body .bool = block body (some .bool) := rfl

attribute [local cbv_eval] boolBody exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def
  bindersAt.eq_def blockAt.eq_def

theorem predicates_checked : calls (predicates false) dispatched = some dispatched := by cbv

theorem pendingEmpty : dispatched.pending = [] := by
  change before.pending = []
  cbv

theorem plainBodies : Bodies (atBodies false).1 (atBodies false).2 dispatched := by
  apply afterDispatch
  have done := callsContinue predicates_checked
    (Bodies.done (Family.Decl.drain_empty _ pendingEmpty))
  rwa [List.append_nil] at done

theorem plainSweep : defineCallables.run (baseState false) = .ok ([],dispatched) :=
  Bodies.pass (scheduled_at false) plainBodies

#print axioms plainSweep
run_cmd Induction.audit ``plainSweep

end F0029.RustSearch.Kernel
