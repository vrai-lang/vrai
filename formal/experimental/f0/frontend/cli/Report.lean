import V11Cert
import CanonicalQuote
import SourceStatement

/-! What a job reports, and the inputs that each of its phases reads again. -/
namespace Report
open Lean
open SourceDraft (Setting)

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

def scope (p : F0.Loading.Plan) (constraints : List Setting) : Scope :=
  ⟨SourceDraft.omitted p, constraints, p.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))⟩

def input : IO Surface.Graph := F0.V11.graphFile "graph.json"
def model : IO String := IO.FS.readFile "model"

elab "modelName%" : term => return toExpr (← model)
elab "programOf%" : term => return toExpr (← F0.V11.programFile "graph.json" (← model))
elab "coverageOf%" : term => do
  return toExpr (F0.V11.coverageOf (← IO.ofExcept (F0.Loading.prepare (← input) (← model))))

end Report
