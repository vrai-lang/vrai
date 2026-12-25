import RustSearchPlain

/- Check a contiguous portion of the production schedule. Fail on the
   first diagnostic. The caller still owes the real pending-work drain. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1700000
set_option cbv.maxSteps 280000
attribute [local cbv_opaque] String.hash Std.HashMap.toList

def before := (atBodies false).2
def tailOf (r : Bool) := (atBodies r).1.tail
def actions (r : Bool) := (tailOf r).take 2
def following (r : Bool) := (tailOf r).drop 2

attribute [local cbv_eval] exprBodyAt.eq_def binaryAt.eq_def defaultBinaryAt.eq_def
  pairAt.eq_def pairRhsAt.eq_def binaryValuesAt.eq_def methodExprAt.eq_def

theorem actions_checked : calls (actions false) before = some before := by cbv

theorem afterActions {t} (rest : Bodies (following false) before t) :
    Bodies (atBodies false).1 before t := by
  apply plainTail
  have done := callsContinue actions_checked rest
  unfold actions following at done
  rw [List.take_append_drop] at done
  exact done

#print axioms afterActions
run_cmd do
  let axs ← Lean.collectAxioms ``afterActions
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "unapproved dependency in afterActions"

end F0029.RustSearch.Kernel
