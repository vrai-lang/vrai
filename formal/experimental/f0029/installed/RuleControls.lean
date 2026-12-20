import Induction
import Pipeline.SymEval

/- Standalone controls for the production operations used by synthTerm.
   No family, syntactic proposal, or well-formed-state premise. -/
namespace F0029.Installed.Rules
open TypedTLA Pipeline Pipeline.SymEval

variable (c : Cfg) (δ : FnEnv) (ρ : ValEnv) (a b : Expr)

theorem inequality :
    evalM c δ ρ (.not (.eq a b)) =
      match evalM c δ ρ a, evalM c δ ρ b with
      | .ok v, .ok w => .ok (.bool (decide (v ≠ w)))
      | _, _ => .err := by
  rw [evalM_not, evalM_eq]
  cases evalM c δ ρ a <;> cases evalM c δ ρ b <;> simp [eqR, notR]

-- Omitting negation or using the first operand twice changes the answer.
theorem crossed :
    evalM c δ ρ (.not (.eq (.boolLit false) (.boolLit true))) = .ok (.bool true) ∧
    evalM c δ ρ (.eq (.boolLit false) (.boolLit true)) = .ok (.bool false) ∧
    evalM c δ ρ (.not (.eq (.boolLit false) (.boolLit false))) = .ok (.bool false) := by
  simp only [inequality, evalM_boolLit, evalM_eq]
  decide

-- Substituting either set expression for the other must be observable.
theorem distinguishSets :
    evalM c δ ρ (.setInsert a .setEmpty) ≠ evalM c δ ρ .setEmpty := by
  rw [evalM_setInsert, evalM_setEmpty]
  cases evalM c δ ρ a <;> simp [insR, canonSet, sortVals, insertSorted, dedupSorted]

#print axioms inequality
#print axioms crossed
#print axioms distinguishSets
run_cmd Induction.audit ``inequality
run_cmd Induction.audit ``crossed
run_cmd Induction.audit ``distinguishSets
end F0029.Installed.Rules
