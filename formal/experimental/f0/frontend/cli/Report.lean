import V11RefineFast
import V11TemporalFast
import V11AssumeFast
import V11HandleQuote
import V11SpecializeQuote
import CanonicalQuote
import LanguageStatementV11
import TemporalStatementV11

/-! What a job reports, and the inputs that each of its phases reads again. -/
namespace Report
open Lean
open SourceDraft (Setting omitted)
open F0.V11 (Obligation Occurrence Standing AskedT Loop V)

deriving instance ToJson for SourceSem.Failure
deriving instance ToJson for F0.V11.StepFailure
deriving instance ToJson for F0.V11.Listing
deriving instance ToJson for F0.V11.Occurrence

/-- What fails: a state, the last step of a trace, a request of `refines` where a trace ends, or a property on a
    behavior that ends in a loop. Each kind has slots of its own. -/
inductive Fault where
  | state (failure : SourceSem.Failure)
  | step (failure : F0.V11.StepFailure)
  | map (failure : F0.V11.RefineFailure)
  | property (at_ : Occurrence)

instance : ToJson Fault where
  toJson
    | .state f => toJson f
    | .step f => toJson f
    | .map (.start k) => .mkObj [("refinementStart", toJson k)]
    | .map (.step k) => .mkObj [("refinementStep", toJson k)]
    | .property k => .mkObj [("propertyFalse", toJson k)]

/-- The outcome with this failure. What the claim covers does not depend on the trace. A property that fails leaves
    the same requests open as a state that does (`TemporalStatementV11.Outcome.older`). -/
def outcome : Option Fault → RefineStatementV11.Outcome
  | none => .safe
  | some (.state f) => .violation [] f
  | some (.step f) => .stepViolation [] f
  | some (.map f) => .refinementViolation [] f
  | some (.property _) => .violation [] .deadlock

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

/-- What becomes of an entry of `properties`. Every other word than `selected` leaves it open. -/
instance : ToJson AskedT where
  toJson
    | .selected _ => "selected"
    | .constrained => "constrained"
    | .reduced => "reduced"
    | .unfair why => .mkObj [("unfair", gapText why)]
    | .unsupported why => .mkObj [("unsupported", gapText why)]

/-- An entry of `properties` as a result lists it, by its occurrence. It is `left` open if the outcome does not
    decide it. A selected one can stay open: no proof was found, or another one fails. -/
structure Property where
  at_ : Occurrence
  standing : AskedT
  left : Bool

instance : ToJson Property where
  toJson e := .mkObj [("position",e.at_.position), ("index",e.at_.index), ("standing",toJson e.standing),
    ("open",e.left)]

/-- What a claim says of the properties. `request` is the digest of the very request that this job answers, so a
    receipt for another one is known by it. `lasso` is the behavior on which a property fails, with its states by
    name, first state first, and the place that the last one goes back to, or null if it stutters. -/
structure Temporal where
  request : String
  properties : List Property
  lasso : Option Json

instance : ToJson Temporal where
  toJson t := .mkObj [("request",t.request), ("properties",toJson t.properties), ("lasso",t.lasso.getD .null)]

/-- Every property with what becomes of it, and an outcome about some of them. -/
structure Judged where
  answers : List (Occurrence × AskedT)
  out : TemporalStatementV11.Outcome

/-- Every setting of the model that the statement is about or leaves out. -/
structure Scope where
  omitted : List Setting
  constraints : List Setting
  pending : List (Nat × List String × List String)
  deriving ToJson

/-- An effect of the model and the handler that stands for it, at its place in the source. -/
instance : ToJson F0.V11.Handle.Binding where
  toJson b := .mkObj [("position",b.position), ("effect",b.effect), ("handler",b.handler)]

/-- What stands for the generic functions of a source: a copy for each list of types that a call asks for, by the name
    that has the types in it. Nothing calls the `idle` ones, and a claim says nothing about them. -/
structure Generics where
  copies : List F0.V11.Specialize.Instance
  idle : List String

instance : ToJson Generics where
  toJson g := .mkObj [("copies",toJson (g.copies.map fun i =>
      Json.mkObj [("function",i.function), ("name",i.name)])), ("idle",toJson g.idle)]

/-- `handlers` has the bindings of a model that binds its effects, and is null for any other. The scope is then that
    of the source and not that of the normal form. `generics` has the copies for a source with generic functions or
    closures that no other reading has a meaning for, and is null for any other.
    `steps` is the setting `step_properties` if the claim covers it. Then `scope` does not list it as
    omitted. It is null if the model does not set it, or if `scope` does list it. `refinements` has every
    request of `refines` if the claim says what became of each. It is null if the model has none, or if the
    claim leaves all of them open. `temporal` has every entry of `properties` if the claim decides one of them, and
    is null for any other claim. `states` counts the trace, that of a lasso too, or the closure that was replayed. It is 0 for
    a symbolic proof. -/
structure Packet where
  model : String
  semantics : String
  strategy : String
  scope : Scope
  handlers : Option (List F0.V11.Handle.Binding)
  generics : Option Generics
  steps : Option F0.V11.Listing
  refinements : Option (List Entry)
  temporal : Option Temporal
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
  /-- `lasso.json`: a behavior that ends in a loop, and the property that fails on it. No closed set of states goes
      with it. -/
  | lasso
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
  /-- `V11TemporalCert`: a fair behavior that ends in a loop, in one piece. -/
  | lasso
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
  | .lasso => "lasso"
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
  | .lasso, _ => .lasso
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

/-- The scope of a claim that decides a property. It covers the steps and has every request of `refines` as well. A
    property that fails decides no request. -/
def scopeT (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (j : Judged) : Scope :=
  let left := RefineStatementV11.leaves j.out.older asked
  ⟨TemporalStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left j.answers j.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The graph of the source. -/
def source : IO Surface.Graph := F0.V11.graphFile "graph.json"
def model : IO String := IO.FS.readFile "model"

/-- The form of a claim. The source decides it, and nothing else in a job does. -/
inductive Form where
  /-- `readC` has to read the source as it is. -/
  | ordinary
  /-- The model binds effects, and `readC` has to read its normal form. -/
  | handled (normal : F0.V11.Handle.Normal)
  /-- The file has generic functions or closures, and `readC` has to read its first-order form. -/
  | generic (normal : F0.V11.Specialize.Normal)
  /-- The model has no states, only assumptions. -/
  | assumptions (context : F0.V11.AssumeContext)

/-- Does a model of this name bind an effect? -/
def binds (g : Surface.Graph) (model : String) : Bool :=
  (F0.V11.Handle.modelsOf model (g.files.flatMap (·.ast.items))).any (·.entries.any F0.V11.Handle.isBinding)

/-- A refusal is about a model that can have a claim of one form only, and has none. A model of the ordinary form
    is refused later, if at all. -/
def formOf (g : Surface.Graph) (model : String) : Except F0.V11.Refusal Form :=
  if binds g model && LanguageStatementV11.apart g model then
    match F0.V11.Handle.normalize g model with
    | .ok n => .ok (.handled n)
    | .error why => .error (.admission why)
  else match F0.V11.readA g model with
    | .ok c => .ok (.assumptions c)
    | .error why => match F0.V11.canonical g model with
      | .error _ => .ok .ordinary
      | .ok (_, _, _, es) => match F0.V11.asks es with
        -- It has states, or nothing to check.
        | .error why => if !why.startsWith "no " then .error (.admission why)
          else if g.files.all F0.V11.Specialize.plainFile || !LanguageStatementV11.unhandled g model then .ok .ordinary
          else match F0.V11.Specialize.specialize g model with
            | .ok n => .ok (.generic n)
            | .error why => .error (.admission s!"generics: {why}")
        | .ok _ => .error why

def form : IO Form := do
  match formOf (← source) (← model) with
  | .ok f => return f
  | .error _ => throw (IO.userError "a source without a claim")

/-- The graph that the states of a claim are about: the source, its normal form, or its first-order form. -/
def input : IO Surface.Graph := do
  match ← form with
  | .handled n => return n.graph
  | .generic n => return n.graph
  | _ => source

def context : IO F0.V11.Context := do
  match F0.V11.readC (← input) (← model) with
  | .ok c => return c
  | .error _ => throw (IO.userError "the model has no meaning")

/-- The same scope with its settings at their places in the source. A first-order form has them where the source does
    (`Specialize.settings`). -/
def settled (s : Scope) : IO Scope := do
  match ← form with
  | .handled n =>
    let some omitted := s.omitted.mapM n.locate | throw (IO.userError "an omitted setting has no place")
    let some constraints := s.constraints.mapM n.locate | throw (IO.userError "a constraint has no place")
    return { s with omitted, constraints }
  | _ => return s

def handlers : IO (Option (List F0.V11.Handle.Binding)) := do
  match ← form with
  | .handled n => return some n.bindings
  | _ => return none

def generics : IO (Option Generics) := do
  match ← form with
  | .generic n => return some ⟨n.instances,n.idle⟩
  | _ => return none

def plan : IO (F0.Loading.Plan × List F0.V11.Filter) := do
  IO.ofExcept (F0.V11.prepare (← input) (← model))

def evidence : IO Evidence := do
  let there ← [("cert.json",Evidence.replay), ("edge.json",.edge), ("map.json",.map), ("lasso.json",.lasso)].filterM
    fun (name, _) => System.FilePath.pathExists name
  match there with
  | [] => return .symbolic
  | [(_, found)] => return found
  | _ => throw (IO.userError "two certificates")

/-- The keys of the properties that a file has something for. -/
def keys (path : String) : IO (List String) := do
  let j ← F0.V11.fileJson path
  let .ok (.obj all) := j.getObjVal? "properties" | throw (IO.userError s!"{path}: properties")
  return all.toList.map (·.1)

/-- Every property of the source in its order, with what becomes of it. -/
def answers : IO (List (Occurrence × AskedT)) := do
  match F0.V11.answers (← input) (← model) with
  | .ok (_, as) => return as.map (·.brief)
  | .error _ => throw (IO.userError "the properties have no meaning")

/-- The one property of `lasso.json` and the behavior on which it fails. -/
def lasso : IO (Occurrence × Loop V) := do
  let [key] ← keys "lasso.json" | throw (IO.userError "a lasso is about one property")
  let [(k, _)] := (← answers).filter (F0.V11.occurrenceKey ·.1 == key) | throw (IO.userError "a lasso without a property")
  return (k, ← F0.V11.entry "lasso.json" key "lasso" F0.V11.Loop.ofJson)

/-- What the evidence says of the properties: one fails (`lasso.json`), or some hold (`temporal.json`, beside a closed
    set of states). Else the claim is an older one, and leaves all of them open. -/
def judged : IO (Option Judged) := do
  let proofs ← System.FilePath.pathExists "temporal.json"
  match ← evidence with
  | .lasso =>
    if proofs then throw (IO.userError "proofs beside a lasso")
    let (k, l) ← lasso
    return some ⟨← answers, .refuted k l⟩
  | .replay =>
    unless proofs do return none
    if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
    let keys ← keys "temporal.json"
    let answers ← answers
    let ks := (answers.map (·.1)).filter fun k => keys.contains (F0.V11.occurrenceKey k)
    if ks.isEmpty || ks.length != keys.length then throw (IO.userError "a proof without a property")
    return some ⟨answers, .holds ks⟩
  | _ => if proofs then throw (IO.userError "proofs without a closure") else return none

/-- What the packet says of the properties. `lasso` is the one of the evidence, by name. -/
def temporal (j : Judged) (lasso : Option Json) : IO Temporal := do
  let left := TemporalStatementV11.leaves j.out j.answers
  return ⟨← IO.FS.readFile "request", j.answers.map fun (k, a) => ⟨k,a,left.contains k⟩, lasso⟩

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
  | .lasso =>
    let (k, l) ← lasso
    return (some (.property k), l.states.length)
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
    has no say in this. Only a symbolic proof has none, a claim that leaves the step properties out, and one about a
    source with copies of its generic functions. A claim that decides a property always has them, also if there are
    none. -/
def asked : IO (Option (List Obligation)) := do
  let (plan, _) ← plan
  let judged := (← judged).isSome
  if (plan.pending.isEmpty && !judged) || (← evidence) matches .symbolic || (← generics).isSome then return none
  let set ← IO.ofExcept (F0.V11.listing plan (← model))
  if set.isSome && (← steps).isNone then
    if judged then throw (IO.userError "properties without the step properties")
    return none
  match F0.V11.placed (← input) (← model) .finite with
  | .ok xs => return some (xs.map (·.1))
  | .error _ => throw (IO.userError "the requests have no meaning")

/-- The scope that the inputs and the evidence give, for the graph of `input`. -/
def claimed : IO Scope := do
  let (plan, filters) ← plan
  match ← asked with
  | none => return scope plan filters (← steps).isSome
  | some os => match ← judged with
    | some j => return scopeT plan filters os j
    | none => return scopeOf plan filters os (← shown).1

/-- The requests as a packet lists them. It lists none if the model has none. -/
def refinements (asked : Option (List Obligation)) (failure : Option Fault) : Option (List Entry) :=
  (asked.filter (!·.isEmpty)).map (entries · failure)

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
elab "contextOf%" : term => return toExpr (← context)
elab "programOf%" : term => return toExpr (← context).base
elab "normalOf%" : term => do
  let .handled n ← form | throwError "this model binds no effect"
  return toExpr n
/-- What of the source the verdict on the normal form covers. -/
elab "sourceCoverage%" : term => do
  let .handled n ← form | throwError "this model binds no effect"
  let some scope := n.scope (← context).base.scope | throwError "a scope without a place in the source"
  return toExpr scope
elab "genericOf%" : term => do
  let .generic n ← form | throwError "this source needs no copies"
  return toExpr n
elab "copies%" : term => do
  let some g ← generics | throwError "this source needs no copies"
  return toExpr g.copies
elab "idle%" : term => do
  let some g ← generics | throwError "this source needs no copies"
  return toExpr g.idle
elab "bindings%" : term => do
  let some bs ← handlers | throwError "this model binds no effect"
  return toExpr bs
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
/-- `judgingOf% r`: the properties and the fairness of the model, beside what `r` says of its refinements. -/
elab "judgingOf% " r:term : term => do
  let c ← F0.V11.temporalContextFile "graph.json" (← model)
  return mkApp4 (mkConst ``F0.V11.TemporalContext.mk)
    (← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext))) (toExpr c.fairness) (toExpr c.standings)
    (toExpr c.judged)
/-- Every property of the source, with what becomes of it. -/
elab "answers%" : term => return toExpr (← answers)
/-- The properties that hold, in the order of the source. -/
elab "holding%" : term => do
  let some ⟨_, .holds ks⟩ ← judged | throwError "no property holds"
  return toExpr ks
/-- The property at one of those places. -/
elab "holdingAt% " i:num : term => do
  let some ⟨_, .holds ks⟩ ← judged | throwError "no property holds"
  let some k := ks[i.getNat]? | throwError "no such property"
  return toExpr k
elab "failingAt%" : term => return toExpr (← lasso).1
elab "failingOn%" : term => return toExpr (← lasso).2
/-- `placesOf% i n`: where each of the `n` steps from position `i` of the trace goes. A step that
    the model does not allow gets a place that the kernel refuses. -/
elab "placesOf% " i:num n:num : term => do
  let p := (← context).base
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
private def scopeExpr : List Setting → Expr
  | [] => mkConst ``SourceDraft.Scope.Full
  | x :: xs => mkApp2 (mkConst ``SourceDraft.Scope.Projected) (toExpr x) (toExpr xs)
elab "scope%" : term => return scopeExpr (← claimed).omitted
/-- The scope and the constraints at their places in the source. -/
elab "sourceScope%" : term => return scopeExpr (← settled (← claimed)).omitted
elab "sourceSlots%" : term => return toExpr (← settled (← claimed)).constraints

/-! ## Models without states

Their jobs have a packet, a plan and a statement of their own. Nothing above is about them but `source`, `model` and
`form`. -/

def assumed : IO F0.V11.AssumeContext := do
  let .assumptions c ← form | throw (IO.userError "this model has states")
  return c

/-- What was found and how it is proved, which nothing trusts. -/
def foundPieces : IO F0.V11.Piece.Found := F0.V11.Piece.foundFile "assume.json"

/-- The outcome that a proof of these pieces would show. -/
def assumeOutcome : IO F0.V11.AssumeOutcome := do IO.ofExcept (← foundPieces).out

/-- `checked`, or the place in the list of the first assumption that is not true. -/
instance : ToJson F0.V11.AssumeOutcome where
  toJson
    | .assumptionsChecked => "checked"
    | .assumptionFalse i => .mkObj [("false", i)]
    | .assumptionFault i => .mkObj [("undefined", i)]

structure AssumePacket where
  model : String
  semantics : String
  strategy : String
  assumptions : List (F0.V11.Occurrence × String)
  omitted : List Setting
  outcome : F0.V11.AssumeOutcome

instance : ToJson AssumePacket where
  toJson p := .mkObj [("model",p.model), ("semantics",p.semantics), ("strategy",p.strategy),
    ("assumptions",toJson (p.assumptions.map fun (at_, name) =>
      Json.mkObj [("position",at_.position), ("index",at_.index), ("name",name)])),
    ("omitted",toJson p.omitted), ("outcome",toJson p.outcome)]

/-- The packet that the inputs and an outcome give. -/
def assumePacket (out : F0.V11.AssumeOutcome) : IO AssumePacket := do
  let c ← assumed
  return ⟨← model,"v1.1","assumptions",c.assumptions.map AssumeStatementV11.entry,AssumeStatementV11.uncovered c,out⟩

elab "assumedOf%" : term => return toExpr (← assumed)
elab "assumptions%" : term => return toExpr ((← assumed).assumptions.map AssumeStatementV11.entry)
elab "uncovered%" : term => return toExpr (AssumeStatementV11.uncovered (← assumed))
elab "assumeOutcome%" : term => return match ← assumeOutcome with
  | .assumptionsChecked => mkConst ``F0.V11.AssumeOutcome.assumptionsChecked
  | .assumptionFalse i => mkApp (mkConst ``F0.V11.AssumeOutcome.assumptionFalse) (toExpr i)
  | .assumptionFault i => mkApp (mkConst ``F0.V11.AssumeOutcome.assumptionFault) (toExpr i)
/-- What the assumption at place `i` comes to, by the pieces. -/
elab "comesTo% " i:num : term => do
  return (← F0.V11.Piece.asserted `Job.context (← assumed) (← foundPieces) i.getNat).2.2
/-- The proof of that, from `Job.leaf0` and so on. -/
elab "answered% " i:num : term => do
  F0.V11.Piece.answered `Job.context (← assumed) (← foundPieces) i.getNat
/-- Theorems for the leaves from `first` up to and without `last`. -/
elab "leaves% " first:num last:num : command => Elab.Command.liftCoreM do
  F0.V11.Piece.leaves `Job.context (← assumed) (← foundPieces) first.getNat last.getNat

end Report
