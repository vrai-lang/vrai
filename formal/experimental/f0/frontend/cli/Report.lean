import V11RefineFast
import CanonicalQuote
import RefineStatementV11

/-! What a job reports, and the inputs that each of its phases reads again. -/
namespace Report
open Lean
open SourceDraft (Setting omitted)
open F0.V11 (Obligation Standing)

deriving instance ToJson for SourceSem.Failure
deriving instance ToJson for F0.V11.StepFailure
deriving instance ToJson for F0.V11.Listing
deriving instance ToJson for F0.V11.Occurrence

/-- What fails: a state, the last step of a trace, or a request of `refines` where a trace ends. Each kind
    has slots of its own. -/
inductive Fault where
  | state (failure : SourceSem.Failure)
  | step (failure : F0.V11.StepFailure)
  | map (failure : F0.V11.RefineFailure)

instance : ToJson Fault where
  toJson
    | .state f => toJson f
    | .step f => toJson f
    | .map (.start k) => .mkObj [("refinementStart", toJson k)]
    | .map (.step k) => .mkObj [("refinementStep", toJson k)]

/-- The outcome with this failure. What the claim covers does not depend on the trace. -/
def outcome : Option Fault → RefineStatementV11.Outcome
  | none => .safe
  | some (.state f) => .violation [] f
  | some (.step f) => .stepViolation [] f
  | some (.map f) => .refinementViolation [] f

def gapText : SourceSem.Gap → String
  | .fuel => "fuel"
  | .construct r s => s!"{r} at {s.lo}"
  | .name x => s!"unknown name {x}"
  | .frame w => w

instance : ToJson Standing where
  toJson
    | .selected => "selected"
    | .fair => "fair"
    | .unsupported why => .mkObj [("unsupported", gapText why)]
    | .unasked => "unasked"

/-- A request as a result lists it, by its occurrence. It is `left` open if the outcome does not decide it,
    and then `Scope.pending` has it too. -/
structure Entry where
  at_ : F0.V11.Occurrence
  spec : List String
  map : List String
  standing : Standing
  left : Bool

instance : ToJson Entry where
  toJson e := .mkObj [("position",e.at_.position), ("index",e.at_.index), ("spec",toJson e.spec),
    ("map",toJson e.map), ("standing",toJson e.standing), ("open",e.left)]

/-- A request by its position, its spec and its map, as the older statements list it. -/
def line (p : F0.Loading.Pending) : Nat × List String × List String :=
  (p.position, p.request.spec.segments.map (·.text), p.request.map.segments.map (·.text))

def entries (asked : List Obligation) (failure : Option Fault) : List Entry := asked.map fun o =>
  let (_, spec, map) := line o.request.pending
  ⟨o.request.at_, spec, map, o.standing, !(outcome failure).decides o⟩

/-- Every setting of the model that the statement is about or leaves out. -/
structure Scope where
  omitted : List Setting
  constraints : List Setting
  pending : List (Nat × List String × List String)
  deriving ToJson

/-- `steps` is the setting `step_properties` if the claim covers it. Then `scope` does not list it as
    omitted. It is null if the model does not set it, or if `scope` does list it. `refinements` has every
    request of `refines` if the claim says what became of each. It is null if the model has none, or if the
    claim leaves all of them open. `states` counts the trace, or the closure that was replayed. It is 0 for
    a symbolic proof. -/
structure Packet where
  model : String
  semantics : String
  strategy : String
  scope : Scope
  steps : Option F0.V11.Listing
  refinements : Option (List Entry)
  failure : Option Fault
  states : Nat
  deriving ToJson

/-- What a job of v1.1 rests on. -/
inductive Evidence where
  /-- `cert.json`: a closure or a trace, which the kernel replays. -/
  | replay
  /-- `edge.json`: a trace whose last step breaks a step property. The kernel replays it. -/
  | edge
  /-- `map.json`: a trace that ends where a request of `refines` fails. The kernel replays it. -/
  | map
  /-- An invariant over symbolic states. There is no certificate of states. -/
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
  /-- `V11StepCert`: a trace whose last step fails, in one piece. -/
  | edge
  /-- `V11RefineCert`: a trace that ends where a request fails, in one piece. -/
  | map
  /-- `SymInduct`: no state is listed. -/
  | symbolic
  deriving BEq

def Route.name : Route → String
  | .whole => "whole"
  | .slots => "slots"
  | .slotsC => "slotsC"
  | .spans => "spans"
  | .spansC => "spansC"
  | .edge => "edge"
  | .map => "map"
  | .symbolic => "symbolic"

/-- Up to about 32 states both ways to replay a closure cost the same. Past that slots need less
    time and far less memory. If the claim is about steps too (`steps`), for step properties or for
    `refines`, the trace of a failing state is read as one within constraints, of which there may be none. -/
def route (evidence : Evidence) (scope : Scope) (steps failed : Bool) (states : Nat) : Route :=
  let held := !scope.constraints.isEmpty
  match evidence, failed with
  | .symbolic, _ => .symbolic
  | .edge, _ => .edge
  | .map, _ => .map
  | .replay, false => if states ≤ 32 then .whole else if held then .slotsC else .slots
  | .replay, true => if states ≤ 1 then .whole else if held || steps then .spansC else .spans

/-- `steps` says whether the claim covers the step properties. If not, they are an omission. -/
def scope (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (steps : Bool) : Scope :=
  ⟨if steps then StepStatementV11.uncovered p else omitted p, SourceStatementV11.slots filters, p.pending.map line⟩

/-- The scope of a claim that has every request of `refines`. Such a claim covers the step properties too.
    What it leaves open depends on the outcome: a counterexample decides no request but the one that fails. -/
def scopeOf (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation)
    (failure : Option Fault) : Scope :=
  let left := RefineStatementV11.leaves (outcome failure) asked
  ⟨RefineStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

def input : IO Surface.Graph := F0.V11.graphFile "graph.json"
def model : IO String := IO.FS.readFile "model"

def plan : IO (F0.Loading.Plan × List F0.V11.Filter) := do
  IO.ofExcept (F0.V11.prepare (← input) (← model))

def evidence : IO Evidence := do
  let there ← [("cert.json",Evidence.replay), ("edge.json",.edge), ("map.json",.map)].filterM fun (name, _) =>
    System.FilePath.pathExists name
  match there with
  | [] => return .symbolic
  | [(_, found)] => return found
  | _ => throw (IO.userError "two certificates")

/-- The outcome that the evidence shows, and the number of its states. -/
def shown : IO (Option Fault × Nat) := do
  match ← evidence with
  | .replay =>
    let c ← F0.V11.certificate "cert.json"
    return (c.failure.map .state, c.states.length)
  | .edge =>
    let c ← F0.V11.stepCertificate "edge.json"
    return (some (.step c.failure), c.states.length)
  | .map =>
    let c ← F0.V11.refineCertificate "map.json"
    return (some (.map c.failure), c.states.length)
  | .symbolic => return (none, 0)

/-- The step properties that the claim of this job covers. The packet only says whether it does. Both
    answers are honest claims, and the one that does not cover them lists them as omitted. What they are
    is read from the source again. -/
def steps : IO (Option F0.V11.Listing) := do
  let said ← IO.ofExcept (Json.parse (← IO.FS.readFile "packet.json") >>= (·.getObjVal? "steps"))
  if said.isNull then return none
  match ← IO.ofExcept (F0.V11.listing (← plan).1 (← model)) with
  | some l => return some l
  | none => throw (IO.userError "no step properties to cover")

/-- Every request with its standing, read from the source again, if the claim of this job has them. The packet
    has no say in this. Only a symbolic proof has none, and a claim that leaves the step properties out. -/
def asked : IO (Option (List Obligation)) := do
  let (plan, _) ← plan
  if plan.pending.isEmpty || (← evidence) matches .symbolic then return none
  let set ← IO.ofExcept (F0.V11.listing plan (← model))
  if set.isSome && (← steps).isNone then return none
  match F0.V11.placed (← input) (← model) .finite with
  | .ok xs => return some (xs.map (·.1))
  | .error _ => throw (IO.userError "the requests have no meaning")

/-- The scope that the inputs and the evidence give. -/
def claimed : IO Scope := do
  let (plan, filters) ← plan
  match ← asked with
  | none => return scope plan filters (← steps).isSome
  | some os => return scopeOf plan filters os (← shown).1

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
/-- `steppedOf% c`: the step properties of the model, over its context `c`. -/
elab "steppedOf% " c:term : term => do
  let s ← F0.V11.stepContextFile "graph.json" (← model)
  return mkApp4 (mkConst ``F0.V11.StepContext.mk) (← Elab.Term.elabTerm c (some (mkConst ``F0.V11.Context)))
    (toExpr s.table) (toExpr s.setting) (toExpr s.properties)
/-- `mappedOf% s`: the requests of the model and what the judged ones run, over its steps `s`. -/
elab "mappedOf% " s:term : term => do
  let c ← F0.V11.refineContextFile "graph.json" (← model) .finite
  return mkApp3 (mkConst ``F0.V11.RefineContext.mk)
    (← Elab.Term.elabTerm s (some (mkConst ``F0.V11.StepContext))) (toExpr c.standings) (toExpr c.refined)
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
elab "listing%" : term => return toExpr (← steps)
elab "standings%" : term => do
  let some os ← asked | throwError "this claim lists no requests"
  return toExpr (os.map RefineStatementV11.Obligation.brief)
elab "scope%" : term => return match (← claimed).omitted with
  | [] => mkConst ``SourceDraft.Scope.Full
  | x :: xs => mkApp2 (mkConst ``SourceDraft.Scope.Projected) (toExpr x) (toExpr xs)

end Report
