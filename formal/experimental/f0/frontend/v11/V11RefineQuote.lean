import V11RefineCert
import V11StepQuote

/-!
# Quoting models with refinement maps

As in `V11StepQuote`, this only writes literals, and the kernel checks each against `readR`.
-/

namespace F0.V11
open Lean Elab Term

deriving instance ToExpr for SourceSem.Gap
deriving instance ToExpr for Occurrence
deriving instance ToExpr for Route
deriving instance ToExpr for Standing
deriving instance ToExpr for RefineFailure
deriving instance ToExpr for Refined
deriving instance ToExpr for RefineContext

def refineContextFile (path model : String) (route : Route) : TermElabM RefineContext := do
  let _ ← stepContextFile path model
  match readR (← graphFile path) model route with
  | .ok c => pure c
  | .error (.admission e) => throwError "refinement: {e}"
  | .error _ => throwError "refinement: no meaning"

/-- What `readR` gives for a model of an exported graph, by the finite route. -/
elab "refine% " path:str model:str : term => do
  return toExpr (← refineContextFile path.getString model.getString .finite)

/-- The same by the route of the states, which judges no request. -/
elab "refineStates% " path:str model:str : term => do
  return toExpr (← refineContextFile path.getString model.getString .states)

end F0.V11
