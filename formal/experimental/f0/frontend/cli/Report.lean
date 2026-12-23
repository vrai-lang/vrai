import V11Cert
import CanonicalQuote
import SourceStatementV11

/-! What a job reports, and the inputs that each of its phases reads again. -/
namespace Report
open Lean
open SourceDraft (Setting omitted)

deriving instance ToJson for SourceSem.Failure

/-- Every setting of the model that the statement is about or leaves out. -/
structure Scope where
  omitted : List Setting
  constraints : List Setting
  pending : List (Nat × List String × List String)
  deriving ToJson

/-- `states` counts the trace, or the closure that was replayed. It is 0 for a symbolic proof. -/
structure Packet where
  model : String
  semantics : String
  strategy : String
  scope : Scope
  failure : Option SourceSem.Failure
  states : Nat
  deriving ToJson

def scope (p : F0.Loading.Plan) (filters : List F0.V11.Filter) : Scope :=
  ⟨omitted p, SourceStatementV11.slots filters, p.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))⟩

def input : IO Surface.Graph := F0.V11.graphFile "graph.json"
def model : IO String := IO.FS.readFile "model"

def plan : IO (F0.Loading.Plan × List F0.V11.Filter) := do
  IO.ofExcept (F0.V11.prepare (← input) (← model))

/-! Literals for the statement, each read from the inputs of the job. -/

elab "modelName%" : term => return toExpr (← model)
elab "contextOf%" : term => return toExpr (← F0.V11.contextFile "graph.json" (← model))
elab "coverageOf%" : term => return toExpr (F0.V11.coverageOf (← plan).1)
elab "slots%" : term => return toExpr (SourceStatementV11.slots (← plan).2)
elab "scope%" : term => return match omitted (← plan).1 with
  | [] => mkConst ``SourceDraft.Scope.Full
  | x :: xs => mkApp2 (mkConst ``SourceDraft.Scope.Projected) (toExpr x) (toExpr xs)

end Report
