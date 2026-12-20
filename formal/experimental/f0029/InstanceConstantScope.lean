import InstanceConstantCase

/- Interpreting a use-supplied value in the callee instead of the
parent keeps the same keys and schedule. The production map differs. -/
namespace F0029.Instance.Case
open _root_.Surface _root_.Surface.Check Constants
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false

def supplied := (constants.find? fun (_,d) => d.unit != d.valueUnit).get (by kernel_rfl)
def misplaced := constants.map fun (k,d) => (k,{d with valueUnit := d.unit})
def wrongScope := view (book.view initial) misplaced

theorem rejectScope :
    wrongScope.constOrder = witness.constantKeys ∧
    (declareConsts false).run (book.view initial) ≠ .ok ((),wrongScope) := by
  refine ⟨by kernel_rfl,?_⟩
  intro eq
  have same := bindings.success.symm.trans eq
  have hit := congrArg (fun x => x.2.consts.get? supplied.1) (Except.ok.inj same)
  have clash := (bindings.exact supplied.1).symm.trans (hit.trans (Constants.lookup misplaced _))
  have diff : (constants.reverse.lookup supplied.1).map ConstDef.valueUnit ≠
      (misplaced.reverse.lookup supplied.1).map ConstDef.valueUnit :=
    of_decide_eq_true (by kernel_rfl)
  exact diff (congrArg (Option.map ConstDef.valueUnit) clash)

#print axioms rejectScope
run_cmd Induction.audit ``rejectScope
end F0029.Instance.Case
