import InstanceConstantCase

/- Keep every binding and change only the schedule. Exercise a real
named dependency, so a permutation of independent declarations does
not qualify as a control. -/
namespace F0029.Instance.Case
open _root_.Surface _root_.Surface.Check Constants
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option Elab.async false

def reversed : St :=
  {view (book.view initial) constants with constOrder := (constants.map Prod.fst).reverse}

theorem rejectReversal :
    ordered units constants.reverse = false ∧
    (declareConsts false).run (book.view initial) ≠ .ok ((),reversed) := by
  refine ⟨by kernel_rfl,?_⟩
  intro eq
  have same := bindings.success.symm.trans eq
  have changed : constants.map Prod.fst ≠ (constants.map Prod.fst).reverse :=
    of_decide_eq_true (by kernel_rfl)
  exact changed (congrArg (fun x => x.2.constOrder) (Except.ok.inj same))

#print axioms rejectReversal
run_cmd Induction.audit ``rejectReversal
end F0029.Instance.Case
