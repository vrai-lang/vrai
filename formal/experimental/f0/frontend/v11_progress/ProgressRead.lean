import Progress
import SymRead
import V11TemporalQuote

/-!
# The fairness and the properties of a source, as terms

These elaborators only write literals. `asks` is what the kernel checks them against.
-/

namespace F0.V11.Progress
open Lean Elab Term

/-- The fairness of the model and its judged properties, in source order. Nothing here lists a state. It is `answers`,
which `readT` uses, without the finite route that `readT` takes for the states. -/
def asks (g : Surface.Graph) (m : String) : Option (Fairness × List JudgedT) :=
  match answers g m with
  | .ok (f, as) => if as.all (·.judged.isSome) then some (f, as.filterMap (·.judged)) else none
  | .error _ => none

private def asksFile (path model : String) : TermElabM (Fairness × List JudgedT) := do
  match asks (← graphFile path) model with
  | some x => pure x
  | none => throwError "a property of the model is not judged"

elab "fairness% " path:str model:str : term => do return toExpr (← asksFile path.getString model.getString).1
elab "properties% " path:str model:str : term => do return toExpr (← asksFile path.getString model.getString).2

/-- A part of a term that is given in full, without the rest of it: the table of a model has every number of a domain
in `init`, and no proof here should meet them. The kernel checks each use by `rfl`. -/
elab "part% " t:term : term => do
  Meta.whnf (← instantiateMVars (← elabTermAndSynthesize t none))

end F0.V11.Progress
