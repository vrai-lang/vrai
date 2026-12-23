import Report
import ConstraintData
import SourceConstraints

/-! Literals for a claim about a model with state constraints. -/
namespace Restrict
open Lean SourceDraft

/-- The draft statement's name for a list of omitted settings. -/
def draft : List Setting → Scope
  | [] => .Full
  | x :: xs => .Projected x xs

def settings (fs : List F0.Constrained.Filter) : List Setting :=
  fs.map (("constraints", ·.position))

private def plan : IO (F0.Loading.Plan × List F0.Constrained.Filter) := do
  IO.ofExcept (F0.Constrained.prepare (← Report.input) (← Report.model))

elab "filteredCoverage%" : term => return toExpr (F0.V11.coverageOf (← plan).1)
elab "filters%" : term => return toExpr (settings (← plan).2)
elab "draftScope%" : term => return match draft (omitted (← plan).1) with
  | .Full => mkConst ``Scope.Full
  | .Projected x xs => mkApp2 (mkConst ``Scope.Projected) (toExpr x) (toExpr xs)

/-- The outcome that the witness proposes, in the words of the statement. -/
def outcome (w : F0.Constrained.Witness) : Outcome :=
  match w.failure with
  | none => .safe
  | some f => .violation w.states.flatten f

end Restrict
