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

/-- How the kernel replays an outcome of v1.1. The proposal and the audit both ask here, so a job
    cannot choose its own final theorem. -/
inductive Route where
  /-- `V11Replay` and `V11Constrain`: a search tree, or a trace in one piece. -/
  | whole
  /-- `V11Fast`: a closure whose successors are found by slot. -/
  | slots
  /-- `V11Span`: a trace in spans of consecutive steps. -/
  | spans
  deriving BEq

def Route.name : Route → String
  | .whole => "whole"
  | .slots => "slots"
  | .spans => "spans"

/-- Up to about 32 states both ways cost the same. Past that slots need less time and far less
    memory. Constraints need `V11Constrain`, which has neither slots nor spans. -/
def route (scope : Scope) (failure : Option SourceSem.Failure) (states : Nat) : Route :=
  if !scope.constraints.isEmpty then .whole else
  match failure with
  | none => if states > 32 then .slots else .whole
  | some _ => if states > 1 then .spans else .whole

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
elab "programOf%" : term => return toExpr (← F0.V11.contextFile "graph.json" (← model)).base
/-- `placesOf% i n`: where each of the `n` steps from position `i` of the trace goes. A step that
    the model does not allow gets a place that the kernel refuses. -/
elab "placesOf% " i:num n:num : term => do
  let p := (← F0.V11.contextFile "graph.json" (← model)).base
  let tr := ((← F0.V11.certificate "cert.json").states.drop i.getNat).take (n.getNat + 1)
  return toExpr <| (tr.zip tr.tail).map fun (w, v) => match p.look v with
    | .ok (ws, _) => (ws.findIdx? (w.same ·)).getD ws.length
    | _ => 0
elab "coverageOf%" : term => return toExpr (F0.V11.coverageOf (← plan).1)
elab "slots%" : term => return toExpr (SourceStatementV11.slots (← plan).2)
elab "scope%" : term => return match omitted (← plan).1 with
  | [] => mkConst ``SourceDraft.Scope.Full
  | x :: xs => mkApp2 (mkConst ``SourceDraft.Scope.Projected) (toExpr x) (toExpr xs)

end Report
