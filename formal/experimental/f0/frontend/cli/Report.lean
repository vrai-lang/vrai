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

/-- What a job of v1.1 rests on. -/
inductive Evidence where
  /-- `cert.json`: a closure or a trace, which the kernel replays. -/
  | replay
  /-- An invariant over symbolic states. There is no `cert.json`. -/
  | symbolic

/-- How the kernel proves an outcome of v1.1. The proposal and the audit both ask here, so a job
    cannot choose its own final theorem. -/
inductive Route where
  /-- `V11Replay` and `V11ConstrainCert`: a search tree, or a trace in one piece. -/
  | whole
  /-- `V11Fast`: a closure whose successors are found by slot. -/
  | slots
  /-- `V11FastC`: the same within constraints. -/
  | slotsC
  /-- `V11Span`: a trace in spans of consecutive steps. -/
  | spans
  /-- The same, and the constraints admit the whole trace. -/
  | spansC
  /-- `SymInduct`: no state is listed. -/
  | symbolic
  deriving BEq

def Route.name : Route → String
  | .whole => "whole"
  | .slots => "slots"
  | .slotsC => "slotsC"
  | .spans => "spans"
  | .spansC => "spansC"
  | .symbolic => "symbolic"

/-- Up to about 32 states both ways to replay a closure cost the same. Past that slots need less
    time and far less memory. -/
def route (evidence : Evidence) (scope : Scope) (failure : Option SourceSem.Failure) (states : Nat) :
    Route :=
  let held := !scope.constraints.isEmpty
  match evidence, failure with
  | .symbolic, _ => .symbolic
  | .replay, none => if states ≤ 32 then .whole else if held then .slotsC else .slots
  | .replay, some _ => if states ≤ 1 then .whole else if held then .spansC else .spans

def scope (p : F0.Loading.Plan) (filters : List F0.V11.Filter) : Scope :=
  ⟨omitted p, SourceStatementV11.slots filters, p.pending.map fun r =>
    (r.position, r.request.spec.segments.map (·.text), r.request.map.segments.map (·.text))⟩

def input : IO Surface.Graph := F0.V11.graphFile "graph.json"
def model : IO String := IO.FS.readFile "model"

def plan : IO (F0.Loading.Plan × List F0.V11.Filter) := do
  IO.ofExcept (F0.V11.prepare (← input) (← model))

def evidence : IO Evidence :=
  return if ← System.FilePath.pathExists "cert.json" then .replay else .symbolic

/-- What `check.py` staged from the registry of symbolic hints. It says which proof to attempt.
    It says nothing about the model. -/
structure Attempt where
  model : String
  /-- The model of `hint_graph.json` whose invariants are the hint. -/
  hint : String
  options : List String
  deriving FromJson

def attempt : IO (Option Attempt) := do
  IO.ofExcept (Json.parse (← IO.FS.readFile "symbolic.json") >>= fromJson?)

/-- Whether the job may rest on a symbolic proof: the registry has a hint for this model, and no
    step constraint, for which there is no rule. -/
def eligible (model : String) (filters : List F0.V11.Filter) (a : Option Attempt) : Bool :=
  a.any (·.model == model) && filters.all (·.kind matches .state)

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
