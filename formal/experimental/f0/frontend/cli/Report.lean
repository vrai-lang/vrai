import V11RefineFast
import V11TemporalFast
import V11FairRefineQuote
import V11AssumeFast
import V11ComposeQuote
import CanonicalQuote
import LanguageStatementV11
import ComposeStatementV11
import FairRefineStatementV11
import TemporalStatementV11
import PlacedBehaviorStatementV11
import OrbitStatementV11
import RankingStatementV11
import SpecRankStatementV11
import ProgressStatementV11
import RecurrenceStatementV11
import FairReachStatementV11
import ExcludedStatementV11
import OmissionStatementV11
import InductiveStatementV11
import HiddenStatementV11
import ContinuationStatementV11
import V11LinkImportsQuote
import V11BehaviorQuote
import V11OrbitQuote
import PastStatementV11
import V11PastQuote
import V11PastBind
import BranchStatementV11
import V11BranchQuote
import ProbStatementV11
import V11ProbQuote
import ConfinedStatementV11
import V11ConfinedQuote

/-! What a job reports, and the inputs that each of its phases reads again. -/
namespace Report
open Lean
open SourceDraft (Setting omitted)
open F0.V11 (Obligation Occurrence Standing AskedT Loop V)

deriving instance ToJson for SourceSem.Failure
deriving instance ToJson for F0.V11.StepFailure
deriving instance ToJson for F0.V11.Listing
deriving instance ToExpr for HiddenStatementV11.Declarations

instance : ToJson HiddenStatementV11.Declarations where
  toJson d := .mkObj [("evidence", "declaration only"), ("hidden", toJson d.hidden),
    ("inputs", toJson d.inputs), ("environment", toJson d.environment),
    ("log", toJson d.log), ("owners", toJson d.owners)]

deriving instance ToJson for F0.V11.Occurrence
deriving instance ToExpr for F0.V11.Expectation
deriving instance ToExpr for OmissionStatementV11.Reason
deriving instance ToExpr for OmissionStatementV11.Omission

instance : ToJson F0.V11.Expectation where
  toJson
    | .ok => "ok"
    | .deadlock => "deadlock"
    | .emptyInit => "empty_init"

instance : ToJson OmissionStatementV11.Omission where
  toJson o := .mkObj [("setting",toJson o.setting), ("reason", match o.reason with
    | .testExpectation x => .mkObj [("test-expectation",toJson x)])]

/-- What fails: a state, the last step of a trace, a request of `refines` where a trace ends, a property on a
    behavior that ends in a loop, or on one a clause of the fairness that a request asks for. Each kind has slots of
    its own. -/
inductive Fault where
  | state (failure : SourceSem.Failure)
  | step (failure : F0.V11.StepFailure)
  | map (failure : F0.V11.RefineFailure)
  | property (at_ : Occurrence)
  | clause (at_ : Occurrence) (place : Nat)

instance : ToJson Fault where
  toJson
    | .state f => toJson f
    | .step f => toJson f
    | .map (.start k) => .mkObj [("refinementStart", toJson k)]
    | .map (.step k) => .mkObj [("refinementStep", toJson k)]
    | .property k => .mkObj [("propertyFalse", toJson k)]
    | .clause k i => .mkObj [("fairnessFalse",
        .mkObj [("position",k.position), ("index",k.index), ("clause",i)])]

/-- The outcome with this failure. What the claim covers does not depend on the trace. A property that fails leaves
    the same requests open as a state that does (`TemporalStatementV11.Outcome.older`). -/
def outcome : Option Fault → RefineStatementV11.Outcome
  | none => .safe
  | some (.state f) => .violation [] f
  | some (.step f) => .stepViolation [] f
  | some (.map f) => .refinementViolation [] f
  | some (.property _) | some (.clause ..) => .violation [] .deadlock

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

/-- What a claim says of the requests whose specs state a fairness, and an outcome about some of them. -/
structure Fairly where
  fairs : FairRefineStatementV11.Fairs
  answers : List (Occurrence × AskedT)
  out : FairRefineStatementV11.Outcome

/-- What a claim says by the one reading of the fairness that has binders and views, and an outcome about some of it. -/
structure Behaving where
  lists : BehaviorStatementV11.Lists
  out : BehaviorStatementV11.Outcome

/-- `fair` is the outcome that decides which requests stay open, if the claim says so of the fair ones too. -/
def entries (asked : List Obligation) (failure : Option Fault) (fair : Option FairRefineStatementV11.Outcome) :
    List Entry := asked.map fun o =>
  let (_, spec, map) := line o.request.pending
  let left := match fair with
    | some out => (FairRefineStatementV11.leaves out asked).any fun q => decide (q.at_ = o.request.at_)
    | none => !(outcome failure).decides o
  ⟨o.request.at_, spec, map, o.standing, left⟩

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

/-- What a property asks that only the reader of the past and of deadlines has a meaning for. -/
instance : ToJson F0.V11.Kind where
  toJson
    | .past => "past"
    | .within k => .mkObj [("within", k)]

/-- An entry of `properties` in a claim that decides one about the past or a deadline. `asks` is there if that reader
    judges it. Then `standing` has why the older one does not. -/
structure Recalled where
  entry : Property
  asks : Option F0.V11.Kind

instance : ToJson Recalled where
  toJson e := .mkObj [("position",e.entry.at_.position), ("index",e.entry.at_.index), ("standing",toJson e.entry.standing),
    ("asks",toJson e.asks), ("open",e.entry.left)]

/-- What such a claim says of the properties, the older ones too. The rest is as in `Temporal`. -/
structure Past where
  request : String
  properties : List Recalled
  lasso : Option Json

instance : ToJson Past where
  toJson t := .mkObj [("request",t.request), ("properties",toJson t.properties), ("lasso",t.lasso.getD .null)]

/-- What a property asks that only a reader after the oldest one has a meaning for. No two of those judge the same one. -/
inductive Asks where
  | timed (k : F0.V11.Kind)
  | branching
  | chance (q : F0.V11.Question)

instance : ToJson Asks where
  toJson
    | .timed k => toJson k
    | .branching => "branching"
    | .chance .almostSurely => "almost-surely"
    | .chance .positivelyAll => "positively-all"
    | .chance .positivelyExists => "positively-exists"

/-- An entry of `properties` in a claim that decides one of branching time or one about chances. The rest is as in `Recalled`. -/
structure Forked where
  entry : Property
  asks : Option Asks

instance : ToJson Forked where
  toJson e := .mkObj [("position",e.entry.at_.position), ("index",e.entry.at_.index), ("standing",toJson e.entry.standing),
    ("asks",toJson e.asks), ("open",e.entry.left)]

/-- What such a claim says of the properties, the older ones too. `failing` shows why one fails, with its states by name:
    a `start`, a `path` with the first state first, or a `run` as the lasso in `Temporal`. -/
structure Branching where
  request : String
  properties : List Forked
  failing : Option Json

instance : ToJson Branching where
  toJson t := .mkObj [("request",t.request), ("properties",toJson t.properties), ("failing",t.failing.getD .null)]

/-- What a part of a property is about, for a model with constraints. -/
instance : ToJson F0.V11.Matter where
  toJson
    | .initial => "initial"
    | .invariant => "invariant"
    | .step => "step"
    | .live => "live"

/-- What becomes of a property of a model with constraints. Only a selected one is judged, by its parts. -/
instance : ToJson F0.V11.AskedQ where
  toJson
    | .selected parts => .mkObj [("selected", toJson parts)]
    | .free => "free"
    | .reduced => "reduced"
    | .unfair why => .mkObj [("unfair", gapText why)]
    | .viewed ks => .mkObj [("viewed", toJson ks)]
    | .vacant ks => .mkObj [("vacant", toJson ks)]
    | .unsupported why => .mkObj [("unsupported", gapText why)]

/-- An entry of `properties` in a claim about properties within constraints. -/
structure Bounded where
  at_ : Occurrence
  standing : F0.V11.AskedQ
  left : Bool

instance : ToJson Bounded where
  toJson e := .mkObj [("position",e.at_.position), ("index",e.at_.index), ("standing",toJson e.standing),
    ("open",e.left)]

/-- What such a claim says of the properties. A property fails on a lasso as in `Temporal`, or at the end of `trace`: at a
    state or on the last step, whether or not the constraints admit it. First state first. -/
structure Confined where
  request : String
  properties : List Bounded
  lasso : Option Json
  trace : Option Json

instance : ToJson Confined where
  toJson t := .mkObj [("request",t.request), ("properties",toJson t.properties), ("lasso",t.lasso.getD .null),
    ("trace",t.trace.getD .null)]

/-- A clause of a fairness for one choice of values of its binders: where the source writes it, and the values as
    `V.toJson` has them. -/
instance : ToJson F0.V11.Instance where
  toJson i := .mkObj [("position",i.at_.position), ("index",i.at_.index), ("strong",i.strong),
    ("names",toJson i.names), ("values",.arr (i.values.map F0.V11.V.toJson).toArray)]

/-- What becomes of a request, by the fairness of its spec. Only a selected one is judged, by these clauses. -/
instance : ToJson F0.V11.Owed where
  toJson
    | .plain _ => "plain"
    | .selected goals => .mkObj [("selected", toJson goals)]
    | .vacant ks => .mkObj [("vacant", toJson ks)]
    | .constrained => "constrained"
    | .reduced => "reduced"
    | .unfair why => .mkObj [("unfair", gapText why)]
    | .unsupported why => .mkObj [("unsupported", gapText why)]

/-- What a claim says of the fair requests, for one request to this job (`Temporal.request`): each request of the
    source, whether it is left open, and the clauses of the model's fairness. `lasso` is the behavior on which a
    clause fails, as in `Temporal`. -/
structure Fair where
  request : String
  owed : List (Occurrence × F0.V11.Owed × Bool)
  model : List F0.V11.Instance
  vacant : List Occurrence
  lasso : Option Json

instance : ToJson Fair where
  toJson f := .mkObj [("request",f.request), ("requests",.arr (f.owed.map fun (k, o, left) =>
      Json.mkObj [("position",k.position), ("index",k.index), ("standing",toJson o), ("open",left)]).toArray),
    ("fairness",toJson f.model), ("vacant",toJson f.vacant), ("lasso",f.lasso.getD .null)]

/-- Both of these in one, for a claim whose properties and requests are judged by the same clauses. `vacant` has the
clauses of the model that stand for nothing, and `views` those that watch a part of the state. -/
structure Behavior where
  request : String
  properties : List Property
  owed : List (Occurrence × F0.V11.Owed × Bool)
  model : List F0.V11.Instance
  vacant : List Occurrence
  views : List Occurrence
  lasso : Option Json

instance : ToJson Behavior where
  toJson b := .mkObj [("request",b.request), ("properties",toJson b.properties),
    ("requests",.arr (b.owed.map fun (k, o, left) =>
      Json.mkObj [("position",k.position), ("index",k.index), ("standing",toJson o), ("open",left)]).toArray),
    ("fairness",toJson b.model), ("vacant",toJson b.vacant), ("views",toJson b.views), ("lasso",b.lasso.getD .null)]

/-- The symmetry that a claim covers, and how many states there are at most, each renaming counted. A counterexample
counts none. -/
structure Symmetry where
  setting : F0.V11.Grouping
  states : Option Nat

instance : ToJson Symmetry where
  toJson s := .mkObj [("position",s.setting.position), ("type",s.setting.type), ("states",toJson s.states)]

/-- The entry of `rankings` that a claim proves, and the property that it is about. -/
structure Ranks where
  settings : F0.V11.Rankings
  source : F0.V11.RankSource

instance : ToJson Ranks where
  toJson r := .mkObj [("position",r.settings.position), ("index",r.source.index), ("property",r.source.property),
    ("helper",r.source.helper), ("fairness",r.settings.fairness), ("properties",r.settings.properties)]

/-- Every property with what becomes of it, and an outcome about some of them. -/
structure Judged where
  answers : List (Occurrence × AskedT)
  out : TemporalStatementV11.Outcome

/-- The same with the ones about the past or a deadline, each with what it asks. -/
structure Recalling where
  answers : List (Occurrence × AskedT)
  timed : List (Occurrence × F0.V11.Kind)
  out : PastStatementV11.Outcome

/-- The same with the ones of branching time, by their places. -/
structure Forking where
  answers : List (Occurrence × AskedT)
  timed : List (Occurrence × F0.V11.Kind)
  places : List Occurrence
  out : BranchStatementV11.Outcome

/-- The property that fails. The model is safe then, and the evidence is its closure. -/
def Forking.failure (f : Forking) : Option Fault :=
  match f.out with
  | .refuted k _ => some (.property k)
  | _ => none

/-- The same with the ones about chances, each with its question. No other property of such a model is judged. -/
structure Chancing where
  answers : List (Occurrence × AskedT)
  places : List (Occurrence × F0.V11.Question)
  out : ProbStatementV11.Outcome

/-- The property that fails. The model is safe then too. -/
def Chancing.failure (c : Chancing) : Option Fault :=
  match c.out with
  | .refuted k _ => some (.property k)
  | _ => none

/-- The same for a model with constraints: `answers` has why the older statement judges none, and `bounds` what becomes of
    each here. -/
structure Confining where
  answers : List (Occurrence × AskedT)
  bounds : List (Occurrence × F0.V11.AskedQ)
  out : ConfinedStatementV11.Outcome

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
  /-- When only callbacks needed the pass, name its actual generated declarations instead. -/
  generated : List String

instance : ToJson Generics where
  toJson g := .mkObj <| [("copies",toJson (g.copies.map fun i =>
      Json.mkObj [("function",i.function), ("name",i.name)])), ("idle",toJson g.idle)] ++
    (if g.generated.isEmpty then [] else [("generated",toJson g.generated)])

/-- Where everything in the one flat file of a source with imports comes from. Every place in a claim about such a
    source is one of that file, and `origins` has the source of each entry of its model. -/
structure Imports where
  items : List F0.V11.Import.Place
  origins : List F0.V11.Import.Origin
  copies : List F0.V11.Import.Copy

instance : ToJson F0.V11.Import.Place where
  toJson p := .mkObj [("file",p.file), ("index",p.index)]

instance : ToJson F0.V11.Import.Origin where
  toJson
    | .entry file model k => .mkObj [("entry",.mkObj [("file",file), ("model",model), ("position",k)])]
    | .value p => .mkObj [("value",toJson p)]
    | .given p k => .mkObj [("given",.mkObj [("file",p.file), ("index",p.index), ("position",k)])]

instance : ToJson Imports where
  toJson i := .mkObj [("items",toJson i.items), ("origins",toJson i.origins), ("copies",toJson (i.copies.map fun c =>
    Json.mkObj [("effect",c.effect), ("handler",c.handler), ("name",c.name)]))]

/-- The statements that a job may prove. This is the whole of the dispatch: `statement` picks one from the inputs and
    the evidence, and the proposal, the final theorem and the gate all ask it. `review_v11/index.json` has a row for
    each. -/
inductive Statement where
  | assumptions | source | step | refine | temporal | past | branch | prob | confined | fairRefine | behavior | compose | imports
  | placedBehavior | orbit | ranking | specRank | progress | recurrence | fairReach | excluded
  deriving BEq

/-- The claim, by its name in Lean. -/
def Statement.claim : Statement → Name
  | .assumptions => ``AssumeStatementV11.Claim
  | .source => ``SourceStatementV11.Claim
  | .step => ``StepStatementV11.Claim
  | .refine => ``RefineStatementV11.Claim
  | .temporal => ``TemporalStatementV11.Claim
  | .past => ``PastStatementV11.Claim
  | .branch => ``BranchStatementV11.Claim
  | .prob => ``ProbStatementV11.Claim
  | .confined => ``ConfinedStatementV11.Claim
  | .fairRefine => ``FairRefineStatementV11.Claim
  | .behavior => ``BehaviorStatementV11.Claim
  | .compose => ``ComposeStatementV11.Claim
  | .imports => ``ComposeStatementV11.ImportClaim
  | .placedBehavior => ``PlacedBehaviorStatementV11.Claim
  | .orbit => ``OrbitStatementV11.Claim
  | .ranking => ``RankingStatementV11.Claim
  | .specRank => ``SpecRankStatementV11.Claim
  | .fairReach => ``FairReachStatementV11.Claim
  | .excluded => ``ExcludedStatementV11.Claim
  | .recurrence => ``RecurrenceStatementV11.Claim
  | .progress => ``ProgressStatementV11.Claim

def Statement.name (s : Statement) : String := s.claim.toString

def Statement.all : List Statement :=
  [.assumptions, .source, .step, .refine, .temporal, .past, .branch, .prob, .confined, .fairRefine, .behavior, .compose,
    .imports, .placedBehavior, .orbit, .ranking, .specRank, .progress, .recurrence, .fairReach, .excluded]

/-- A part of a result that says what the claim is about beside its states, by its field there. -/
inductive Part where
  | steps | refinements | temporal | past | branching | chances | confined | fair | behavior | handlers | generics | imports | symmetry
  | ranking | specRank | progress | recurrence | fairReach | excluded
  deriving BEq

def Part.all : List Part :=
  [.steps, .refinements, .temporal, .past, .branching, .chances, .confined, .fair, .behavior, .handlers, .generics,
    .imports, .symmetry, .ranking, .specRank, .progress, .recurrence, .fairReach, .excluded]

def Part.name : Part → String
  | .steps => "step_properties"
  | .refinements => "refinements"
  | .temporal => "temporal"
  | .past => "past"
  | .branching => "branching"
  | .chances => "chances"
  | .confined => "confined"
  | .fair => "fair"
  | .behavior => "behavior"
  | .handlers => "handlers"
  | .generics => "generics"
  | .imports => "imports"
  | .symmetry => "symmetry"
  | .ranking => "ranking"
  | .specRank => "spec_rank"
  | .fairReach => "fair_reach"
  | .excluded => "excluded_successor"
  | .recurrence => "conditional_recurrence"
  | .progress => "progress"

/-- The parts of a result by one statement: at least one of each list in `needs`, and any in `may`. It has no others. -/
structure Shape where
  needs : List (List Part)
  may : List Part

def Shape.fits (s : Shape) (parts : List Part) : Bool :=
  s.needs.all (·.any parts.contains) && parts.all fun p => s.may.contains p || s.needs.any (·.contains p)

/-- What a result by this statement has. `Statement::shape` in the binary is the same table, and `review_v11/index.json`
    has a copy of this one. No two statements about states have a set of parts in common. A part that is not listed is
    refused: the statement does not prove what it says. -/
def Statement.shape : Statement → Shape
  | .assumptions | .source => ⟨[],[]⟩
  | .step => ⟨[[.steps]],[]⟩
  | .refine => ⟨[[.refinements]],[.steps]⟩
  | .temporal => ⟨[[.temporal]],[.steps, .refinements]⟩
  | .past => ⟨[[.past]],[.steps, .refinements]⟩
  | .branch => ⟨[[.branching]],[.steps, .refinements]⟩
  | .prob => ⟨[[.chances]],[.steps, .refinements]⟩
  | .confined => ⟨[[.confined]],[.steps, .refinements]⟩
  | .fairRefine => ⟨[[.fair], [.refinements]],[.steps, .temporal]⟩
  | .behavior => ⟨[[.behavior]],[.steps, .refinements]⟩
  | .compose => ⟨[[.handlers, .generics]],[.steps, .refinements]⟩
  | .imports => ⟨[[.imports]],[.handlers, .generics, .steps, .refinements]⟩
  | .placedBehavior => ⟨[[.behavior], [.handlers, .generics, .imports]],[.steps, .refinements]⟩
  | .orbit => ⟨[[.symmetry]],[]⟩
  | .ranking => ⟨[[.ranking]],[]⟩
  | .specRank => ⟨[[.specRank]],[]⟩
  | .fairReach => ⟨[[.fairReach]],[]⟩
  | .excluded => ⟨[[.excluded]],[]⟩
  | .recurrence => ⟨[[.recurrence], [.confined]],[]⟩
  | .progress => ⟨[[.progress]],[.steps]⟩

/-- What a result is an answer to: the digest of the very request, and the statement that is proved. A receipt for
    another request, or one that names another statement, is known by it. -/
structure Receipt where
  request : String
  statement : String
  deriving ToJson

/-- `handlers` has the bindings of a model that binds its effects, and is null for any other. Every place is one of
    the source and none is one of the normal form (`sourced`). `generics` has the copies for a source with generic functions or
    closures that no other reading has a meaning for, and is null for any other.
    `steps` is the setting `step_properties` if the claim covers it. Then `scope` does not list it as
    omitted. It is null if the model does not set it, or if `scope` does list it. `refinements` has every
    request of `refines` if the claim says what became of each. It is null if the model has none, or if the
    claim leaves all of them open. `temporal` has every entry of `properties` if the claim decides one of them, and
    is null for any other claim. `past` is there instead if it decides one about the past or a deadline,
    `branching` if it decides one of branching time, `chances` if it decides one about chances, and `confined` if it decides
    one within constraints. `fair` is there if it decides a request whose spec states a fairness. `states` counts the trace, that of a lasso too, or the closure that was replayed. It is 0 for
    a symbolic proof. `omissions` has each setting that was dropped unjudged, with the reason, and is null if there is
    none. `imports` has the places of a source that was made one file, `behavior` is there instead of
    `temporal` and `fair` if one reading of the fairness decides both, `symmetry` if the claim covers that setting, and
    `ranking` if it proves one. -/
structure Packet where
  receipt : Receipt
  model : String
  semantics : String
  strategy : String
  scope : Scope
  handlers : Option (List F0.V11.Handle.Binding)
  generics : Option Generics
  steps : Option F0.V11.Listing
  refinements : Option (List Entry)
  temporal : Option Temporal := none
  past : Option Past := none
  branching : Option Branching := none
  chances : Option Branching := none
  confined : Option Confined := none
  fair : Option Fair := none
  imports : Option Imports := none
  behavior : Option Behavior := none
  symmetry : Option Symmetry := none
  ranking : Option Ranks := none
  omissions : Option (List OmissionStatementV11.Omission) := none
  inductive_ : Option F0.V11.Listing := none
  trace : Option HiddenStatementV11.Declarations := none
  continuation : Option (List F0.V11.Instance) := none
  failure : Option Fault
  states : Nat
  deriving ToJson

/-- Every part that this packet has. The pattern is complete, so a new field does not compile until it is placed here. -/
def Packet.parts : Packet → List Part
  | ⟨_receipt, _model, _semantics, _strategy, _scope, handlers, generics, steps, refinements, temporal, past, branching, chances,
      confined, fair, imports, behavior, symmetry, ranking, _omissions, _inductive, _trace, _continuation, _failure, _states⟩ =>
    ([(.steps,steps.isSome), (.refinements,refinements.isSome), (.temporal,temporal.isSome), (.past,past.isSome),
      (.branching,branching.isSome), (.chances,chances.isSome), (.confined,confined.isSome), (.fair,fair.isSome), (.behavior,behavior.isSome), (.handlers,handlers.isSome), (.generics,generics.isSome), (.imports,imports.isSome),
      (.symmetry,symmetry.isSome), (.ranking,ranking.isSome)] : List (Part × Bool)).filterMap
        fun (p, there) => if there then some p else none

/-- A packet by this statement has the parts that it proves, and no others. The proposal and the audit both ask here. -/
def Packet.fits (p : Packet) (s : Statement) : IO Unit := do
  unless s != .assumptions && s.shape.fits p.parts do
    throw (IO.userError s!"parts that {s.name} does not have: {p.parts.map (·.name)}")

/-- What a job of v1.1 rests on. -/
inductive Evidence where
  /-- `cert.json`: a closure or a trace, which the kernel replays. -/
  | replay
  /-- `edge.json`: a trace whose last step breaks a step property. The kernel replays it. -/
  | edge
  /-- `map.json`: a trace that ends where a request of `refines` fails. The kernel replays it. -/
  | map
  /-- `lasso.json`: a behavior that ends in a loop, and the property that fails on it. A watched view
      also requires a closed set of states. -/
  | lasso
  /-- `miss.json`: the same for a property of the past or a deadline, with the place where it fails. -/
  | miss
  /-- `exit.json`: a trace, and the property that fails at its end in a model with constraints. -/
  | exit
  /-- `round.json`: the same for a property that fails on a behavior within the constraints. -/
  | round
  /-- `clause.json`: such a behavior, and the clause of a request's fairness that fails on it.
      A view in either fairness also requires a closed set of states. -/
  | clause
  /-- `orbit.json`: representatives of a closure or a trace, with the renamings between them. -/
  | orbit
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
  /-- `V11PastCert`: such a behavior for a property of the past or a deadline. -/
  | miss
  /-- `V11ConfinedCert`: a trace that ends where a property fails, in one piece. -/
  | exit
  /-- The same for a behavior within the constraints. -/
  | round
  /-- `V11FairRefineCert`: such a behavior for a clause of a request's fairness. -/
  | clause
  /-- `V11OrbitCert`: a closure up to renaming, or a trace that is replayed as it is. -/
  | orbit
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
  | .miss => "miss"
  | .exit => "exit"
  | .round => "round"
  | .clause => "clause"
  | .orbit => "orbit"
  | .symbolic => "symbolic"

/-- Up to about 32 states both ways to replay a closure cost the same. Past that slots need less
    time and far less memory. If the claim is about steps too (`steps`), for step properties or for
    `refines`, the trace of a failing state is read as one within constraints, of which there may be none. The
    proof that a fair request holds looks states up in a tree, so its closure is always one (`fair`). -/
def route (evidence : Evidence) (scope : Scope) (steps failed : Bool) (states : Nat) (fair : Bool := false) : Route :=
  let held := !scope.constraints.isEmpty
  match evidence, failed with
  | .symbolic, _ => .symbolic
  | .edge, _ => .edge
  | .map, _ => .map
  | .lasso, _ => .lasso
  | .miss, _ => .miss
  | .exit, _ => .exit
  | .round, _ => .round
  | .clause, _ => .clause
  | .orbit, _ => .orbit
  | .replay, false => if fair || states ≤ 32 then .whole else if held then .slotsC else .slots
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

/-- The same for one that decides a property of the past or a deadline. -/
def scopeP (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (r : Recalling) : Scope :=
  let left := RefineStatementV11.leaves r.out.below.older asked
  ⟨PastStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left r.answers r.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The same for one that decides a property of branching time. If it fails the model is safe, and every request holds. -/
def scopeW (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (f : Forking) : Scope :=
  let left := RefineStatementV11.leaves f.out.below.below.older asked
  ⟨BranchStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left f.answers f.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The same for one that decides a property about chances. If it fails the model is safe too. -/
def scopeD (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (c : Chancing) : Scope :=
  let left := RefineStatementV11.leaves c.out.below.below.below.older asked
  ⟨ProbStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left c.answers c.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The same for one that decides a property within constraints. -/
def scopeC (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (r : Confining) : Scope :=
  let left := RefineStatementV11.leaves r.out.below.older asked
  ⟨ConfinedStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left r.answers r.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The scope of a claim that decides a fair request. It covers all that one about a property does. -/
def scopeF (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (f : Fairly) : Scope :=
  let left := FairRefineStatementV11.leaves f.out asked
  ⟨FairRefineStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left f.answers f.fairs.vacant f.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The same for one that decides something by the one reading of the fairness. -/
def scopeB (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (asked : List Obligation) (b : Behaving) : Scope :=
  let left := FairRefineStatementV11.leaves b.out.below asked
  ⟨BehaviorStatementV11.retained p (asked.map RefineStatementV11.Obligation.brief) left b.lists b.out,
    SourceStatementV11.slots filters, left.map (line ·.pending)⟩

/-- The scope of a claim that covers a symmetry, and of one that proves a ranking. Neither is about the steps or the
requests, so both omit those if there are any. -/
def scopeO (p : F0.Loading.Plan) : Scope := ⟨OrbitStatementV11.uncovered p, [], p.pending.map line⟩
def scopeK (p : F0.Loading.Plan) (filters : List F0.V11.Filter) (r : Ranks) : Scope :=
  ⟨RankingStatementV11.uncovered p r.settings r.source, SourceStatementV11.slots filters, p.pending.map line⟩

/-- What a symbolic proof is about, if the source has a ranking that can be read: the first such entry of `rankings`.
    The property that it names, and no others, is then part of the claim. -/
def ranks (p : F0.Loading.Plan) (model : String) : Option Ranks :=
  match F0.V11.rankingsOf p model with
  | .error _ => none
  | .ok settings => (List.range settings.entries.length).findSome? fun k =>
    (F0.V11.rankSource p model settings k).toOption.map (⟨settings, ·⟩)

/-- The same for the entry at place `k`, which the proposer may have found to say more than the first. -/
def rankAt (p : F0.Loading.Plan) (model : String) (k : Nat) : Option Ranks :=
  match F0.V11.rankingsOf p model with
  | .error _ => none
  | .ok settings => (F0.V11.rankSource p model settings k).toOption.map (⟨settings, ·⟩)

/-- Whether a symbolic proof judges the requests of `refines`. It has no rule for a fairness, so it is about all of
    them or about none. -/
def judgeable (os : List Obligation) : Bool := os.all (·.standing matches .selected)

-- The proposal, subject and audit run in separate Lean processes. Within each,
-- reread the whole file every time, but only decode unchanged bytes once.
-- Expansion can rewrite graph.json while original.json stays the same.
private abbrev GraphCache := IO.Ref (Option (String × Surface.Graph))
private initialize currentGraph : GraphCache ← IO.mkRef none
private initialize originalGraph : GraphCache ← IO.mkRef none

private def readGraph (cache : GraphCache) (path : String) : IO (String × Surface.Graph) := do
  let text ← IO.FS.readFile path
  if let some (previous, graph) ← cache.get then
    if text == previous then return (previous, graph)
  match Json.parse text >>= Surface.decodeGraph with
  | .ok graph =>
    cache.set (some (text, graph))
    return (text, graph)
  | .error e => throw (IO.userError s!"{path}: {e}")

/-- The graph of the source. -/
def source : IO Surface.Graph := Prod.snd <$> readGraph currentGraph "graph.json"
def model : IO String := IO.FS.readFile "model"

/-- What a proof by induction that the proposer found is about, if this job is for one. Nothing trusts it: it chooses
    among claims that each list what they leave out, and the audit reads the rest from the source. -/
structure Covers where
  steps : Bool
  requests : Bool
  ranking : Option Nat

def covers : IO (Option Covers) := do
  let found ← IO.ofExcept (Json.parse (← IO.FS.readFile "engine.json"))
  let .ok said := found.getObjVal? "induction" | return none
  -- A fixture of the proof engine's controls says nothing, and then the source alone decides.
  if said == Json.mkObj [] then return none
  return some ⟨← IO.ofExcept (said.getObjValAs? Bool "steps"), ← IO.ofExcept (said.getObjValAs? Bool "requests"),
    (said.getObjValAs? Nat "ranking").toOption⟩

/-- The form of a claim. The source decides it, and nothing else in a job does. -/
inductive Form where
  /-- `readC` has to read the source as it is. -/
  | ordinary
  /-- The model binds effects, or its file has generic functions or closures, or both. `readR` has to read the one
      normal form of `compose`. With `flat` that is the normal form of the one file of a source with imports. -/
  | composed (flat : Option F0.V11.Import.Flat) (normal : F0.V11.Compose.Normal)
  /-- The model has no states, only assumptions. -/
  | assumptions (context : F0.V11.AssumeContext)

/-- Does a model of this name bind an effect? -/
def binds (g : Surface.Graph) (model : String) : Bool :=
  (F0.V11.Handle.modelsOf model (g.files.flatMap (·.ast.items))).any (·.entries.any F0.V11.Handle.isBinding)

/-- The form of a source as it is written. A refusal is about a model that can have a claim of one form only, and has
    none. A model of the ordinary form is refused later, if at all. -/
def written (g : Surface.Graph) (model : String) : Except F0.V11.Refusal Form :=
  let composed := fun (_ : Unit) => match F0.V11.Compose.compose g model with
    | .ok n => .ok (.composed none n)
    | .error why => .error (.admission why)
  -- A file with generic functions beside a local spec has no canonical program at all.
  let copied := fun (_ : Unit) =>
    if g.files.all F0.V11.Specialize.plainFile || !LanguageStatementV11.unhandled g model then .ok .ordinary
    else composed ()
  if binds g model && LanguageStatementV11.apart g model then composed ()
  else match F0.V11.readA g model with
    | .ok c => .ok (.assumptions c)
    | .error why => match F0.V11.canonical g model with
      | .error _ => copied ()
      | .ok (_, _, _, es) => match F0.V11.asks es with
        -- It has states, or nothing to check.
        | .error why => if !why.startsWith "no " then .error (.admission why) else copied ()
        | .ok _ => .error why

/-- The form of a source. One that has none as it is written, because an effect or a generic function is in another
    file or a handler is inherited or shared, has the form of its one flat file. So no source that has a form without
    this gets another one by it. -/
def formOf (g : Surface.Graph) (model : String) : Except F0.V11.Refusal Form :=
  let flat := fun (_ : Unit) => match F0.V11.Import.flatten g model with
    | .error e => .error (.admission ("imports: " ++ e))
    | .ok f => match F0.V11.Compose.compose f.graph model with
      | .error e => .error (.admission e)
      | .ok n => .ok (.composed (some f) n)
  match written g model, F0.V11.Import.needed g with
  -- The handler may be one that a base binds. Then nothing is bound here, and the source does not load as it is.
  | .ok .ordinary, true => match F0.V11.prepare g model with
    | .ok _ => .ok .ordinary
    | .error _ => flat ()
  | .ok f, _ => .ok f
  | .error why, false => .error why
  | .error _, true => flat ()

def form : IO Form := do
  match formOf (← source) (← model) with
  | .ok f => return f
  | .error _ => throw (IO.userError "a source without a claim")

private abbrev Expansion := Option (Surface.Graph × F0.V11.Listing)
private initialize lastExpansion : IO.Ref (Option (String × String × Expansion)) ← IO.mkRef none

private def expandOrdinary (g : Surface.Graph) (m : String) : Expansion := do
  let found ← InductiveStatementV11.expand g m
  let .ok .ordinary := formOf g m | none
  let .ok .ordinary := formOf found.1 m | none
  return found

/-- The original request stays separate from the graph read by the inner proof. Only ordinary
    stateful models have a claim here. Composed forms have their own source positions. -/
def expanded : IO (Option (Surface.Graph × F0.V11.Listing)) := do
  unless ← System.FilePath.pathExists "original.json" do return none
  let (text, g) ← readGraph originalGraph "original.json"
  let m ← model
  if let some (previous, name, result) ← lastExpansion.get then
    if m == name && text == previous then return result
  let result := expandOrdinary g m
  lastExpansion.set (some (text, m, result))
  return result

/-- The normal form, if the claim is about the source by way of one. -/
def composed : IO (Option F0.V11.Compose.Normal) := do
  match ← form with
  | .composed _ n => return some n
  | _ => return none

/-- The one file of a source with imports, if its claim is about that. -/
def flat : IO (Option F0.V11.Import.Flat) := do
  match ← form with
  | .composed f _ => return f
  | _ => return none

def imports : IO (Option Imports) := return (← flat).map fun f => ⟨f.items,f.origins,f.copies⟩

/-- The graph that the states of a claim are about: the source or its normal form. -/
def input : IO Surface.Graph := do
  match ← composed with
  | some n => return n.graph
  | none => source

def context : IO F0.V11.Context := do
  match F0.V11.readC (← input) (← model) with
  | .ok c => return c
  | .error _ => throw (IO.userError "the model has no meaning")

private def placed {α} (what : String) : Option α → IO α
  | some x => return x
  | none => throw (IO.userError s!"{what} has no place in the source")

/-- A role declaration on the same source graph. A rewritten graph needs its own placement. -/
def hiddenRoles (scope : Scope) : IO (Option HiddenStatementV11.Declarations) := do
  unless scope.omitted.any (fun e => HiddenStatementV11.keys.contains e.1) do return none
  let .ordinary ← form | return none
  return HiddenStatementV11.listing (← source) (← model)

/-- This wrapper uses the original graph and its finite closure. -/
def standalone (scope : Scope) : IO (Option (List F0.V11.Instance × F0.V11.TemporalContext)) := do
  unless scope.omitted.any (·.1 == "fairness") do return none
  let .ordinary ← form | return none
  if (← expanded).isSome || (← hiddenRoles scope).isSome then return none
  return ContinuationStatementV11.read (← source) (← model)

def continuation (scope : Scope) : IO (Option (List F0.V11.Instance)) := do
  unless ← System.FilePath.pathExists "continuation.json" do return none
  return (← standalone scope).map Prod.fst

/-- The same scope with everything at its place in the source, as `ComposeStatementV11.Placed` has it. -/
def settled (s : Scope) : IO Scope := do
  if let some (_, listed) ← expanded then
    return { s with omitted := ← placed "inductive" (InductiveStatementV11.remaining listed s.omitted) }
  if let some roles ← hiddenRoles s then
    return { s with omitted := ← placed "trace declarations" (HiddenStatementV11.remaining roles s.omitted) }
  if let some instances ← continuation s then
    return { s with omitted := ← placed "fairness" (ContinuationStatementV11.remaining instances s.omitted) }
  let some n ← composed | return s
  return ⟨← placed "an omitted setting" (s.omitted.mapM (ComposeStatementV11.omissionAt n)),
    ← placed "a constraint" (s.constraints.mapM n.setting),
    ← placed "a request" (s.pending.mapM fun (i, spec, map) => (n.position i).map (·, spec, map))⟩

/-- The settings that are dropped unjudged, at their places in the source. A claim about the assumptions has none:
    its own statement lists every setting that it drops. -/
def omissions : IO (List OmissionStatementV11.Omission) := do
  match ← form with
  | .assumptions _ => return []
  | .ordinary => return OmissionStatementV11.unjudged (← source) (← model)
  | .composed _ n =>
    let found := OmissionStatementV11.placed n.graph (← model) (ComposeStatementV11.omissionAt n)
    placed "an omitted setting" found

/-- The same packet with everything at its place in the source. The proposal and the audit both write this one. -/
def sourced (p : Packet) : IO Packet := do
  let dropped ← omissions
  let p := { p with omissions := if dropped.isEmpty then none else some dropped }
  if let some (_, listed) ← expanded then
    return { p with inductive_ := some listed, scope := ← settled p.scope }
  if let some roles ← hiddenRoles p.scope then
    return { p with trace := some roles, scope := ← settled p.scope }
  if let some instances ← continuation p.scope then
    return { p with continuation := some instances, scope := ← settled p.scope }
  let some n ← composed | return p
  let refinements ← p.refinements.mapM (·.mapM fun e => return { e with at_ := ← placed "a request" (n.request e.at_) })
  let failure ← match p.failure with
    | some (.map f) => pure (some (.map (← placed "a failure" (n.failure f))))
    | some (.property k) =>
      pure (some (.property (← placed "a property" (PlacedBehaviorStatementV11.entryAt n "properties" k))))
    | some (.clause k i) => pure (some (.clause (← placed "a request" (n.request k)) i))
    | f => pure f
  let behavior ← p.behavior.mapM fun b => do
    let clause := fun k => placed "a clause" (PlacedBehaviorStatementV11.entryAt n "fairness" k)
    return { b with
      properties := ← b.properties.mapM fun e => return { e with
        at_ := ← placed "a property" (PlacedBehaviorStatementV11.entryAt n "properties" e.at_) }
      owed := ← b.owed.mapM fun (k, o) => return (← placed "a request" (n.request k), o)
      model := ← b.model.mapM fun i => placed "a clause" (PlacedBehaviorStatementV11.instanceAt n i)
      vacant := ← b.vacant.mapM clause, views := ← b.views.mapM clause }
  return { p with scope := ← settled p.scope, steps := ← placed "a setting" (ComposeStatementV11.listingAt n p.steps),
                  refinements, failure, behavior }

def handlers : IO (Option (List F0.V11.Handle.Binding)) := do
  return (← composed).bind fun n => n.handled.map (·.bindings)

/-- The copies, if the first pass had anything to do. -/
def generics : IO (Option Generics) := do
  let .composed imported n ← form | return none
  let read := (imported.map (·.graph)).getD (← source)
  if read.files.all F0.V11.Specialize.plainFile then return none
  let g := n.generic
  if !g.instances.isEmpty || !g.idle.isEmpty then return some ⟨g.instances, g.idle, []⟩
  -- A callback applied in place can trigger specialization without generating declarations.
  -- In that case the handler or import must account for the composition.
  if g.made == 0 && (n.handled.isSome || imported.isSome) then return none
  let [f] := g.graph.files | throw (IO.userError "expected one specialized file")
  let names := (f.ast.items.drop g.kept.length).filterMap F0.V11.Specialize.madeName
  unless !names.isEmpty && names.length == g.made do
    throw (IO.userError "missing generated callback declarations")
  return some ⟨[], [], names⟩

def plan : IO (F0.Loading.Plan × List F0.V11.Filter) := do
  IO.ofExcept (F0.V11.prepare (← input) (← model))

def evidence : IO Evidence := do
  let there ← [("cert.json",Evidence.replay), ("edge.json",.edge), ("map.json",.map), ("lasso.json",.lasso),
      ("miss.json",.miss), ("exit.json",.exit), ("round.json",.round), ("clause.json",.clause), ("orbit.json",.orbit)].filterM
    fun (name, _) => System.FilePath.pathExists name
  match there with
  | [] => return .symbolic
  | [(_, found)] => return found
  | _ => throw (IO.userError "two certificates")

/-- The keys of the properties, or of the requests, that a file has something for. -/
def keys (path : String) (field : String := "properties") : IO (List String) := do
  let j ← F0.V11.fileJson path
  let .ok (.obj all) := j.getObjVal? field | throw (IO.userError s!"{path}: {field}")
  return all.toList.map (·.1)

/-- Every property of the source in its order, with what becomes of it. -/
def answers : IO (List (Occurrence × AskedT)) := do
  match F0.V11.answers (← input) (← model) with
  | .ok (_, as) => return as.map (·.brief)
  | .error _ => throw (IO.userError "the properties have no meaning")

/-- Everything that the one reading of the fairness gives, if the claim of this source goes by that one. It does if the
    source has a normal form of its own, which no older statement about fairness reads, or if this reading judges a
    property or a request that the older ones leave open. The evidence has no say in this. -/
def broadly : IO (Option BehaviorStatementV11.Lists) := do
  let .ok b := F0.V11.behaviors (← input) (← model) | return none
  let lists := BehaviorStatementV11.listsOf b
  let properties := (lists.asked.filter (·.2.judged)).map (·.1)
  let requests := (lists.owed.filter (·.2.judged)).map (·.1)
  if properties.isEmpty && requests.isEmpty then return none
  if (← composed).isSome then return some lists
  let older : List Occurrence := match F0.V11.answers (← input) (← model) with
    | .ok (_, as) => ((as.map (·.brief)).filter (·.2.judged)).map (·.1)
    | .error _ => []
  let owed : List Occurrence := match F0.V11.rows (← input) (← model) with
    | .ok (x, rs) => ((FairRefineStatementV11.fairsOf x rs).owed.filter (·.2.judged)).map (·.1)
    | .error _ => []
  return if properties.all older.contains && requests.all owed.contains then none else some lists

/-- Every property that a lasso may be about. -/
def standing : IO (List (Occurrence × AskedT)) := do
  match ← broadly with
  | some lists => return lists.asked
  | none => answers

/-- The one property of `lasso.json` and the behavior on which it fails. -/
def lasso : IO (Occurrence × Loop V) := do
  let [key] ← keys "lasso.json" | throw (IO.userError "a lasso is about one property")
  let [(k, _)] := (← standing).filter (F0.V11.occurrenceKey ·.1 == key) | throw (IO.userError "a lasso without a property")
  return (k, ← F0.V11.entry "lasso.json" key "lasso" F0.V11.Loop.ofJson)

/-- Whether the evidence is about a property of branching time: `branch.json` beside a closed set of states. Then
    `past.json` and `temporal.json` belong to the same claim. -/
def forks : IO Bool := System.FilePath.pathExists "branch.json"

/-- Whether the evidence is about a property about chances: `odds.json` beside a closed set of states. No proof about another
    property goes with it. -/
def deals : IO Bool := System.FilePath.pathExists "odds.json"

/-- The engine can suggest a proof without a closure. Read its entire scope again from the source.
    This route only proves all the properties together, without deadlines or other obligations. -/
def history (found : Json) : IO (Option Recalling) := do
  unless found == Json.mkObj [("large", true), ("history", true)] do return none
  unless (← F0.V11.fileJson "hint.json").isNull && (← composed).isNone do return none
  let g ← input
  let m ← model
  let (p, _) ← plan
  unless F0.V11.PastInduct.noSteps g m && F0.V11.refineFree g m && (ranks p m).isNone do return none
  let .ok js := F0.V11.timely g m | return none
  if js.isEmpty || !js.all (·.form matches .always _) then return none
  let as ← answers
  let places := js.map (·.at_)
  unless decide (places = as.map (·.1)) do return none
  let r : Recalling := ⟨as, js.map (·.brief), .holds [] places⟩
  return if (scopeP p [] [] r).omitted.isEmpty then some r else none

/-- A miss, a proof over a closed set of states, or a symbolic proof over history bits. -/
def recalls : IO Bool := do
  if ← forks then return false
  if ← System.FilePath.pathExists "past.json" then return true
  match ← evidence with
  | .miss => return true
  | .symbolic => return (← history (← F0.V11.fileJson "engine.json")).isSome
  | _ => return false

/-- Every property of the past and every deadline that is judged, with what it asks. -/
def timed : IO (List (Occurrence × F0.V11.Kind)) := do
  match F0.V11.timely (← input) (← model) with
  | .ok js => return js.map (·.brief)
  | .error _ => throw (IO.userError "the past has no meaning")

/-- The one property of `miss.json`, the behavior on which it fails, and the place where it does. -/
def miss : IO (Occurrence × Loop V × F0.V11.Miss) := do
  let [key] ← keys "miss.json" | throw (IO.userError "a miss is about one property")
  let [(k, _)] := (← timed).filter (F0.V11.occurrenceKey ·.1 == key) | throw (IO.userError "a miss without a property")
  return (k, ← F0.V11.entry "miss.json" key "broken" fun j => j.getObjVal? "lasso" >>= F0.V11.Loop.ofJson,
    ← F0.V11.entry "miss.json" key "broken" F0.V11.Miss.ofJson)

/-- The places among `all` that a file has proofs for. It has one at least, and none for another place. -/
def proved (name : String) (all : List Occurrence) : IO (List Occurrence) := do
  let keys ← keys name
  let ks := all.filter fun k => keys.contains (F0.V11.occurrenceKey k)
  if ks.isEmpty || ks.length != keys.length then throw (IO.userError "a proof without a property")
  return ks

/-- What such evidence says: one of these properties fails, or some hold, and some of the older ones with them. -/
def recalling : IO (Option Recalling) := do
  unless ← recalls do return none
  if (← broadly).isSome || (← composed).isSome then throw (IO.userError "the past by another reading")
  let there := fun name => System.FilePath.pathExists name
  if ← there "fair.json" then throw (IO.userError "fair requests beside the past")
  match ← evidence with
  | .symbolic =>
    if (← there "past.json") || (← there "temporal.json") then throw (IO.userError "finite proofs beside induction")
    return ← history (← F0.V11.fileJson "engine.json")
  | .miss =>
    if (← there "past.json") || (← there "temporal.json") then throw (IO.userError "proofs beside a miss")
    let (k, l, _) ← miss
    return some ⟨← answers, ← timed, .refuted k l⟩
  | .replay =>
    if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
    let (answers, timed) := (← answers, ← timed)
    let older ← if ← there "temporal.json" then proved "temporal.json" (answers.map (·.1)) else pure []
    return some ⟨answers, timed, .holds older (← proved "past.json" (timed.map (·.1)))⟩
  | _ => throw (IO.userError "proofs without a closure")

/-- Every property of branching time that is judged. -/
def branched : IO (List Occurrence) := do
  match F0.V11.branched (← input) (← model) with
  | .ok js => return js.map (·.at_)
  | .error _ => throw (IO.userError "branching time has no meaning")

/-- What the evidence says of those: some hold, and some of the older ones with them, or one fails. An entry of
    `branch.json` with `failing` is about one that fails, and then the file has no other and there are no other proofs. -/
def forking : IO (Option Forking) := do
  unless ← forks do return none
  if (← broadly).isSome || (← composed).isSome then throw (IO.userError "branching time by another reading")
  let there := fun name => System.FilePath.pathExists name
  if ← there "fair.json" then throw (IO.userError "fair requests beside branching time")
  unless (← evidence) matches .replay do throw (IO.userError "proofs without a closure")
  if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
  let (answers, timed, places) := (← answers, ← timed, ← branched)
  let ks ← proved "branch.json" places
  let file ← F0.V11.fileJson "branch.json"
  let fails := ks.filter fun k =>
    (file.getObjVal? "properties" >>= (·.getObjVal? (F0.V11.occurrenceKey k)) >>= (·.getObjVal? "failing")).isOk
  let older := fun name all => do if ← there name then proved name all else pure []
  let (hs, ls) := (← older "temporal.json" (answers.map (·.1)), ← older "past.json" (timed.map (·.1)))
  match fails with
  | [] => return some ⟨answers, timed, places, .holds hs ls ks⟩
  | k :: _ =>
    unless hs.isEmpty && ls.isEmpty && ks.length == 1 do throw (IO.userError "proofs beside a failure")
    return some ⟨answers, timed, places,
      .refuted k (← F0.V11.entry "branch.json" (F0.V11.occurrenceKey k) "failing" F0.V11.Failing.ofJson)⟩

/-- Every property about chances that is judged, with its question. -/
def questioned : IO (List (Occurrence × F0.V11.Question)) := do
  match F0.V11.questions (← input) (← model) with
  | .ok js => return js.map fun j => (j.at_,j.ask)
  | .error _ => throw (IO.userError "chances have no meaning")

/-- What the evidence says of those: some hold, or one fails. An entry of `odds.json` with `start` is about one that fails, and
    then the file has no other. -/
def chancing : IO (Option Chancing) := do
  unless ← deals do return none
  if (← broadly).isSome || (← composed).isSome then throw (IO.userError "chances by another reading")
  for name in ["temporal.json", "past.json", "branch.json", "fair.json"] do
    if ← System.FilePath.pathExists name then throw (IO.userError "other proofs beside chances")
  unless (← evidence) matches .replay do throw (IO.userError "proofs without a closure")
  if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
  let (answers, places) := (← answers, ← questioned)
  let ks ← proved "odds.json" (places.map (·.1))
  let file ← F0.V11.fileJson "odds.json"
  let fails := ks.filter fun k =>
    (file.getObjVal? "properties" >>= (·.getObjVal? (F0.V11.occurrenceKey k)) >>= (·.getObjVal? "start")).isOk
  match fails with
  | [] => return some ⟨answers, places, .holds ks⟩
  | k :: _ =>
    unless ks.length == 1 do throw (IO.userError "proofs beside a failure")
    return some ⟨answers, places, .refuted k (← F0.V11.entry "odds.json" (F0.V11.occurrenceKey k) "start" F0.V11.V.ofJson)⟩

/-- Every property of a model with constraints, with what becomes of it. -/
def bounds : IO (List (Occurrence × F0.V11.AskedQ)) := do
  match F0.V11.confined (← input) (← model) with
  | .ok (_, as) => return as.map (·.brief)
  | .error _ => throw (IO.userError "the properties have no meaning within the constraints")

/-- The one property of a file, and what the file has for it. -/
private def boundEntry {α} (path kind : String) (read : Json → Except String α) : IO (Occurrence × α) := do
  let [key] ← keys path | throw (IO.userError s!"{path} is about one property")
  let [(k, _)] := (← bounds).filter (F0.V11.occurrenceKey ·.1 == key) | throw (IO.userError s!"{path} without a property")
  return (k, ← F0.V11.entry path key kind read)

/-- The property of `exit.json` and the trace, last state first, at whose end it fails. -/
def exit_ : IO (Occurrence × List V) := boundEntry "exit.json" "trace" F0.V11.traceOfJson
/-- The property of `round.json` and the behavior on which it fails. -/
def round : IO (Occurrence × Loop V) := boundEntry "round.json" "lasso" F0.V11.Loop.ofJson

/-- What the evidence says of the properties within the constraints: one fails, or some hold (`confined.json`, beside a closed
    set of states). -/
def confining : IO (Option Confining) := do
  let there := fun name => System.FilePath.pathExists name
  let proofs ← there "confined.json"
  let alone := do
    if (← composed).isSome then throw (IO.userError "properties within constraints of a normal form")
    for name in ["temporal.json", "past.json", "fair.json"] do
      if ← there name then throw (IO.userError s!"{name} beside properties within constraints")
  match ← evidence with
  | .exit =>
    if proofs then throw (IO.userError "proofs beside a trace")
    alone
    let (k, tr) ← exit_
    return some ⟨← answers, ← bounds, .broken k tr⟩
  | .round =>
    if proofs then throw (IO.userError "proofs beside a lasso")
    alone
    let (k, l) ← round
    return some ⟨← answers, ← bounds, .refuted k l⟩
  | .replay =>
    unless proofs do return none
    alone
    if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
    let bounds ← bounds
    return some ⟨← answers, bounds, .holds (← proved "confined.json" (bounds.map (·.1)))⟩
  | _ => if proofs then throw (IO.userError "proofs without a closure") else return none

/-- What the evidence says of the properties: one fails (`lasso.json`), or some hold (`temporal.json`, beside a closed
    set of states). Else the claim is an older one, and leaves all of them open. -/
def judged : IO (Option Judged) := do
  if (← broadly).isSome || (← recalls) || (← forks) || (← deals) then return none
  let proofs ← System.FilePath.pathExists "temporal.json"
  -- The statements about a normal form that are not of the one reading say nothing of the properties.
  if (← composed).isSome then
    if proofs || (← evidence) matches .lasso then throw (IO.userError "properties of a normal form")
    return none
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

/-- Every request of the source with what the fairness of its spec makes of it, and the fairness of the model. -/
def fairs : IO FairRefineStatementV11.Fairs := do
  match F0.V11.rows (← input) (← model) with
  | .ok (x, rs) => return FairRefineStatementV11.fairsOf x rs
  | .error _ => throw (IO.userError "the fairness of the requests has no meaning")

/-- Every request that a clause may be about. -/
def owing : IO (List (Occurrence × F0.V11.Owed)) := do
  match ← broadly with
  | some lists => return lists.owed
  | none => return (← fairs).owed

/-- The one request of `clause.json`, the place of the clause that fails among those that its spec asks for, and the
    behavior on which it does. -/
def clause : IO (Occurrence × Nat × Loop V) := do
  let [key] ← keys "clause.json" "requests" | throw (IO.userError "a lasso is about one request")
  let [(k, _)] := (← owing).filter (F0.V11.occurrenceKey ·.1 == key)
    | throw (IO.userError "a lasso without a request")
  return (k, ← F0.V11.requestEntry "clause.json" key "clause" fromJson?,
    ← F0.V11.requestEntry "clause.json" key "lasso" F0.V11.Loop.ofJson)

/-- What the evidence says of the fair requests: a clause of one fails (`clause.json`), a trace ends where one of
    them does, or some hold (`fair.json`, beside a closed set of states). Else the claim is an older one, and leaves
    all of them open. -/
def fairly : IO (Option Fairly) := do
  if (← broadly).isSome then return none
  let proofs ← System.FilePath.pathExists "fair.json"
  if (← composed).isSome then
    if proofs || (← evidence) matches .clause then throw (IO.userError "fair requests of a normal form")
    return none
  match ← evidence with
  | .clause =>
    if proofs then throw (IO.userError "proofs beside a lasso")
    let (k, i, l) ← clause
    return some ⟨← fairs, ← answers, .refuted k i l⟩
  | .map =>
    if proofs then throw (IO.userError "proofs beside a trace")
    let c ← F0.V11.refineCertificate "map.json"
    let fairs ← fairs
    unless fairs.owed.any fun x => decide (x.1 = c.failure.at_) && x.2.judged do return none
    return some ⟨fairs, ← answers, .violation c.states c.failure⟩
  | .replay =>
    unless proofs do return none
    if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
    let keys ← keys "fair.json" "requests"
    let fairs ← fairs
    let ks := (fairs.owed.map (·.1)).filter fun k => keys.contains (F0.V11.occurrenceKey k)
    if ks.isEmpty || ks.length != keys.length then throw (IO.userError "a proof without a request")
    let ps := match ← judged with
      | some ⟨_, .holds ps⟩ => ps
      | _ => []
    return some ⟨fairs, ← answers, .holds ps ks⟩
  | _ => if proofs then throw (IO.userError "proofs without a closure") else return none

/-- What the evidence says by the one reading of the fairness, for a source whose claim goes by that: a property or a
    clause of a request fails on a behavior, a trace ends where a fair request does, or some of both hold, beside a
    closed set of states. Else the claim is an older one, and leaves all of them open. -/
def behaving : IO (Option Behaving) := do
  let some lists ← broadly | return none
  let there := fun name => System.FilePath.pathExists name
  let proofs := (← there "temporal.json") || (← there "fair.json")
  match ← evidence with
  | .lasso =>
    if proofs then throw (IO.userError "proofs beside a lasso")
    let (k, l) ← lasso
    return some ⟨lists, .refuted k l⟩
  | .clause =>
    if proofs then throw (IO.userError "proofs beside a lasso")
    let (k, i, l) ← clause
    return some ⟨lists, .broken k i l⟩
  | .map =>
    if proofs then throw (IO.userError "proofs beside a trace")
    let c ← F0.V11.refineCertificate "map.json"
    unless lists.owed.any fun x => decide (x.1 = c.failure.at_) && x.2.judged do return none
    return some ⟨lists, .violation c.states c.failure⟩
  | .replay =>
    unless proofs do return none
    if (← F0.V11.certificate "cert.json").failure.isSome then throw (IO.userError "proofs beside a trace")
    let read := fun (name field : String) (all : List Occurrence) => do
      unless ← there name do return []
      let keys ← keys name field
      let ks := all.filter fun k => keys.contains (F0.V11.occurrenceKey k)
      if ks.isEmpty || ks.length != keys.length then throw (IO.userError "a proof of nothing")
      return ks
    return some ⟨lists, .holds (← read "temporal.json" "properties" (lists.asked.map (·.1)))
      (← read "fair.json" "requests" (lists.owed.map (·.1)))⟩
  | _ => if proofs then throw (IO.userError "proofs without a closure") else return none

/-- What the packet says of all that. `lasso` is the one of the evidence, by name. -/
def behavior (b : Behaving) (asked : List Obligation) (lasso : Option Json) : IO Behavior := do
  let open_ := BehaviorStatementV11.unproved b.out b.lists.asked
  let left := FairRefineStatementV11.leaves b.out.below asked
  return { request := ← IO.FS.readFile "request"
           properties := b.lists.asked.map fun (k, a) => ⟨k,a,open_.contains k⟩
           owed := b.lists.owed.map fun (k, o) => (k, o, left.any fun q => decide (q.at_ = k))
           model := b.lists.model, vacant := b.lists.vacant, views := b.lists.views, lasso }

/-- What the packet says of the fair requests. `lasso` is the one of the evidence, by name. -/
def fair (f : Fairly) (asked : List Obligation) (lasso : Option Json) : IO Fair := do
  let left := FairRefineStatementV11.leaves f.out asked
  return ⟨← IO.FS.readFile "request", f.fairs.owed.map fun (k, o) => (k, o, left.any fun q => decide (q.at_ = k)),
    f.fairs.model, f.fairs.vacant, lasso⟩

/-- What the packet says of the properties. `lasso` is the one of the evidence, by name. -/
def temporal (j : Judged) (lasso : Option Json) : IO Temporal := do
  let left := TemporalStatementV11.leaves j.out j.answers
  return ⟨← IO.FS.readFile "request", j.answers.map fun (k, a) => ⟨k,a,left.contains k⟩, lasso⟩

/-- The same if it decides one about the past or a deadline. -/
def past (r : Recalling) (lasso : Option Json) : IO Past := do
  let left := PastStatementV11.leaves r.out r.answers
  return ⟨← IO.FS.readFile "request", r.answers.map fun (k, a) =>
    ⟨⟨k,a,left.contains k⟩,(r.timed.find? fun x => decide (x.1 = k)).map (·.2)⟩, lasso⟩

/-- The same if it decides one within constraints. `shown` is the lasso or the trace of the evidence, by name. -/
def confinement (r : Confining) (shown : Option Json) : IO Confined := do
  let left := ConfinedStatementV11.leaves r.out r.answers
  let properties := r.bounds.map fun (k, a) => ⟨k,a,left.contains k⟩
  let request ← IO.FS.readFile "request"
  match r.out with
  | .broken .. => return ⟨request, properties, none, ← shown.mapM fun j => IO.ofExcept (j.getObjVal? "states")⟩
  | _ => return ⟨request, properties, shown, none⟩

/-- The behavior or the trace on which a property fails, by the names of the source, which `named` gives. -/
def shownBy (named : Loop V → Except String Json) : ConfinedStatementV11.Outcome → Except String (Option Json)
  | .refuted _ l => some <$> named l
  | .broken _ tr => match Loop.of tr.reverse .stutters with
    | some l => some <$> named l
    | none => throw "empty trace"
  | _ => pure none

/-- The same if it decides one of branching time. `failing` is what shows a failure, by name. -/
def branching (f : Forking) (failing : Option Json) : IO Branching := do
  let left := BranchStatementV11.leaves f.out f.answers
  return ⟨← IO.FS.readFile "request", f.answers.map fun (k, a) =>
    ⟨⟨k,a,left.contains k⟩, if f.places.contains k then some .branching else
      (f.timed.find? fun x => decide (x.1 = k)).map (.timed ·.2)⟩, failing⟩

/-- The same if it decides one about chances. -/
def chances (c : Chancing) (failing : Option Json) : IO Branching := do
  let left := ProbStatementV11.leaves c.out c.answers
  return ⟨← IO.FS.readFile "request", c.answers.map fun (k, a) =>
    ⟨⟨k,a,left.contains k⟩, (c.places.find? fun x => decide (x.1 = k)).map (.chance ·.2)⟩, failing⟩

/-- The outcome that the evidence shows, and the number of its states. Of a property of branching time or about chances that
    fails, these are all states of the model. -/
def shown : IO (Option Fault × Nat) := do
  match ← evidence with
  | .replay =>
    let c ← F0.V11.certificate "cert.json"
    let failure := ((← forking).bind (·.failure)).or ((← chancing).bind (·.failure))
    return (failure.or (c.failure.map .state), c.states.length)
  | .edge =>
    let c ← F0.V11.stepCertificate "edge.json"
    return (some (.step c.failure), c.states.length)
  | .map =>
    let c ← F0.V11.refineCertificate "map.json"
    return (some (.map c.failure), c.states.length)
  | .lasso =>
    let (k, l) ← lasso
    return (some (.property k), l.states.length)
  | .miss =>
    let (k, l, _) ← miss
    return (some (.property k), l.states.length)
  | .exit =>
    let (k, tr) ← exit_
    return (some (.property k), tr.length)
  | .round =>
    let (k, l) ← round
    return (some (.property k), l.states.length)
  | .clause =>
    let (k, i, l) ← clause
    return (some (.clause k i), l.states.length)
  | .orbit =>
    let c ← F0.V11.orbitCertificate "orbit.json"
    return (c.failure.map .state, if c.failure.isSome then c.trace.length else c.count)
  | .symbolic => return (none, 0)

/-- The symmetry of the model, and whether a claim that covers it says all that an older one does. It is not about the
    steps or the requests, so a model that sets either has the older claim, which leaves the symmetry out. -/
def orbits (g : Surface.Graph) (model : String) (plan : F0.Loading.Plan) : Option F0.V11.OrbitContext := do
  -- `readO` lists every start, and no model without a symmetry needs that.
  guard ((F0.V11.leftOut plan "symmetry") matches .ok (some _))
  guard (plan.pending.isEmpty && (F0.V11.listing plan model).toOption == some none)
  (F0.V11.readO g model).toOption

/-- The symmetry that the evidence is about. -/
def symmetry : IO (Option Symmetry) := do
  unless (← evidence) matches .orbit do return none
  if (← composed).isSome then throw (IO.userError "a symmetry of a normal form")
  let (plan, _) ← plan
  let some o := orbits (← source) (← model) plan | throw (IO.userError "a symmetry without a reading")
  let c ← F0.V11.orbitCertificate "orbit.json"
  return some ⟨o.symmetry, if c.failure.isSome then none else some c.count⟩

/-- The ranking that a symbolic proof is about, read from the source. -/
def ranking : IO (Option Ranks) := do
  unless (← evidence) matches .symbolic do return none
  if (← composed).isSome then throw (IO.userError "a symbolic proof of a normal form")
  let some said ← covers | return ranks (← plan).1 (← model)
  let some k := said.ranking | return none
  let some found := rankAt (← plan).1 (← model) k | throw (IO.userError "no such ranking")
  return some found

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
    has no say in this. A claim that leaves the step properties out has none, and neither has a symbolic proof if one
    of them is not `judgeable`. A claim that decides a property or a fair request always has them, also if there are none, and so has one by way of a normal form. -/
def asked : IO (Option (List Obligation)) := do
  let (plan, _) ← plan
  let all := (← judged).isSome || (← recalling).isSome || (← forking).isSome || (← chancing).isSome || (← confining).isSome || (← fairly).isSome ||
    (← behaving).isSome || (← composed).isSome
  if plan.pending.isEmpty && !all then return none
  if (← evidence) matches .orbit then return none
  if (← ranking).isSome then return none
  let set ← IO.ofExcept (F0.V11.listing plan (← model))
  if set.isSome && (← steps).isNone then
    if all then throw (IO.userError "a claim about everything without the step properties")
    return none
  let symbolic := (← evidence) matches .symbolic
  if symbolic && (← covers).any (!·.requests) then return none
  match F0.V11.placed (← input) (← model) .finite with
  | .ok xs =>
    let xs := xs.map (·.1)
    return if symbolic && !judgeable xs then none else some xs
  | .error _ => if symbolic then return none else throw (IO.userError "the requests have no meaning")

/-- The scope that the inputs and the evidence give, for the graph of `input`. -/
def claimed : IO Scope := do
  let (plan, filters) ← plan
  if (← symmetry).isSome then return scopeO plan
  if let some r ← ranking then return scopeK plan filters r
  match ← asked with
  | none => return scope plan filters (← steps).isSome
  | some os =>
    if let some f ← forking then return scopeW plan filters os f
    if let some c ← chancing then return scopeD plan filters os c
    if let some r ← recalling then return scopeP plan filters os r
    if let some r ← confining then return scopeC plan filters os r
    match ← behaving, ← fairly, ← judged with
    | some b, _, _ => return scopeB plan filters os b
    | none, some f, _ => return scopeF plan filters os f
    | none, none, some j => return scopeT plan filters os j
    | none, none, none => return scopeOf plan filters os (← shown).1

/-- **The dispatch.** One statement for each job, from the source and what the evidence is about. Each is about more
    than those after it, and none is a choice of the job: a certificate that fits another one fails there. -/
def statement : IO Statement := do
  let form ← form
  if form matches .assumptions _ then return .assumptions
  if (← symmetry).isSome then return .orbit
  if (← ranking).isSome then return .ranking
  if (← behaving).isSome then return if form matches .composed .. then .placedBehavior else .behavior
  if let .composed flat _ := form then return if flat.isSome then .imports else .compose
  if (← forking).isSome then return .branch
  if (← chancing).isSome then return .prob
  if (← recalling).isSome then return .past
  if (← confining).isSome then return .confined
  if (← fairly).isSome then return .fairRefine
  if (← judged).isSome then return .temporal
  if (← asked).isSome then return .refine
  return if (← steps).isSome then .step else .source

def receipt (s : Statement) : IO Receipt := return ⟨← IO.FS.readFile "request", s.name⟩

/-- The requests as a packet lists them. It lists none if the model has none. -/
def refinements (asked : Option (List Obligation)) (failure : Option Fault)
    (fair : Option FairRefineStatementV11.Outcome := none) : Option (List Entry) := (asked.filter (!·.isEmpty)).map (entries · failure fair)

/-- The step-constraint rule in SymStart and SymInduct applies to state and step safety.
Keep requests for refinement or rankings on their existing routes. -/
def eligible (p : F0.Loading.Plan) (filters : List F0.V11.Filter) : Bool :=
  filters.all (·.kind matches .state) ||
    (p.pending.isEmpty && (F0.V11.leftOut p "rankings" matches .ok none))

/-! Literals for the statement, each read from the inputs of the job. -/

elab "modelName%" : term => return toExpr (← model)
elab "omissions%" : term => return toExpr (← omissions)
elab "inductiveListing%" : term => do
  let some (_, listed) ← expanded | throwError "no inductive setting"
  return toExpr listed
/-- Check each constrained state with the same context as the subject. -/
elab "slicec_each " path:str at_:str : command =>
  F0.V11.Fast.perState.slice path.getString at_.getString (some context)

elab "slicec_quarter " path:str at_:str i:num : command =>
  F0.V11.Fast.perState.slice path.getString at_.getString (some context) (pass := .quarter i.getNat)

elab "slicec_join " path:str at_:str : command =>
  F0.V11.Fast.perState.slice path.getString at_.getString (some context) (pass := .join)

elab "contextOf%" : term => return toExpr (← context)
elab "programOf%" : term => return toExpr (← context).base
private def normal : Elab.Term.TermElabM F0.V11.Compose.Normal := do
  let some n ← composed | throwError "this model has no normal form of its own"
  return n
elab "normalOf%" : term => return toExpr (← normal)
/-- What of the source the verdict on the normal form covers. -/
elab "sourceCoverage%" : term => do
  let some scope := (← normal).scope (← context).base.scope | throwError "a scope without a place in the source"
  return toExpr scope
elab "idle%" : term => return toExpr (← normal).generic.idle
elab "bindings%" : term => return toExpr (← normal).bindings
def readable {α} (what : String) : Except F0.V11.Refusal α → Elab.Term.TermElabM α
  | .ok c => return c
  | .error (.admission why) => throwError "{what}: {why}"
  | .error _ => throwError "{what}: no meaning"
-- Quote only the new fields at each layer. Rereading the underlying
-- context can repeat a large initializer. Bound checks the assembled
-- literals against the full source reader.
/-- `steppedOf% c`: the step properties of the model, over its context `c`. -/
elab "steppedOf% " c:term : term => do
  if (← IO.ofExcept (F0.V11.listing (← plan).1 (← model))).isNone then
    return ← Elab.Term.elabTerm (← `(F0.V11.StepContext.mk $c (F0.V11.Context.base $c) none [])) none
  let s ← readable "step properties" (F0.V11.readS (← input) (← model))
  return mkApp4 (mkConst ``F0.V11.StepContext.mk) (← Elab.Term.elabTerm c (some (mkConst ``F0.V11.Context)))
    (toExpr s.table) (toExpr s.setting) (toExpr s.properties)
/-- `mappedOf% s`: the requests of the model and what the judged ones run, over its steps `s`. -/
elab "mappedOf% " s:term : term => do
  let xs ← readable "refinement" (F0.V11.placed (← input) (← model) .finite)
  return mkApp3 (mkConst ``F0.V11.RefineContext.mk)
    (← Elab.Term.elabTerm s (some (mkConst ``F0.V11.StepContext)))
    (toExpr (xs.map fun x => (x.1.request.at_, x.1.standing))) (toExpr (xs.filterMap (·.2)))
/-- `judgingOf% r`: the properties and the fairness of the model, beside what `r` says of its refinements. -/
elab "judgingOf% " r:term : term => do
  let (fairness, answers) ← readable "properties" (F0.V11.answers (← input) (← model))
  return mkApp4 (mkConst ``F0.V11.TemporalContext.mk)
    (← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext)))
    (toExpr fairness) (toExpr (answers.map (·.brief))) (toExpr (answers.filterMap (·.judged)))
elab "continuingOf% " r:term : term => do
  let some (_, c) ← standalone (← claimed) | throwError "no standalone fairness"
  return mkApp4 (mkConst ``F0.V11.TemporalContext.mk)
    (← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext))) (toExpr c.fairness) (toExpr c.standings)
    (toExpr c.judged)

elab "fairInstances%" : term => do
  let some instances ← continuation (← claimed) | throwError "no continuation"
  return toExpr instances

elab "continuationWays%" : term => do
  let j ← IO.ofExcept (Json.parse (← IO.FS.readFile "continuation.json"))
  return toExpr (← IO.ofExcept (F0.V11.Map.ofJson F0.V11.Way.ofJson j))

private def behaviorContext : Elab.Term.TermElabM F0.V11.BehaviorContext := do
  readable "behavior" (F0.V11.readB (← input) (← model))
/-- `behavingOf% r`: the one fairness, every property and every request, beside what `r` says of the refinements. -/
elab "behavingOf% " r:term : term => do
  let c ← behaviorContext
  return mkAppN (mkConst ``F0.V11.BehaviorContext.mk)
    #[← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext)), toExpr c.model, toExpr c.asks, toExpr c.judged,
      toExpr c.owes, toExpr c.all, toExpr c.goals]
/-- `fairOf% r`: the fairness of the model and of the specs, beside what `r` says of the refinements. -/
elab "fairOf% " r:term : term => do
  let c ← readable "fair refinement" (F0.V11.readF (← input) (← model))
  return mkAppN (mkConst ``F0.V11.FairContext.mk)
    #[← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext)), toExpr c.model, toExpr c.standings, toExpr c.all,
      toExpr c.judged]
deriving instance ToExpr for FairRefineStatementV11.Fairs
deriving instance ToExpr for BehaviorStatementV11.Lists
private def lists : Elab.Term.TermElabM BehaviorStatementV11.Lists := do
  let some l ← broadly | throwError "this source has the older reading of its fairness"
  return l
elab "lists%" : term => return toExpr (← lists)
/-- The one file of a source with imports, and the places of everything there. -/
private def flatOf : Elab.Term.TermElabM F0.V11.Import.Flat := do
  match ← flat with
  | some f => return f
  | none => IO.ofExcept (F0.V11.Import.flatten (← source) (← model))
elab "flatOf%" : term => return toExpr (← flatOf)
elab "items%" : term => return toExpr (← flatOf).items
elab "origins%" : term => return toExpr (← flatOf).origins
elab "copies%" : term => return toExpr (← flatOf).copies
/-- The symmetry, the number of its atoms and where a state holds them. -/
private def orbitContext : Elab.Term.TermElabM F0.V11.OrbitContext := do
  readable "symmetry" (F0.V11.readO (← source) (← model))
elab "symmetryOf%" : term => return toExpr (← orbitContext).symmetry
elab "atomsOf%" : term => return toExpr (← orbitContext).size
elab "shapeOf%" : term => return toExpr (← orbitContext).shape
elab "fairs%" : term => return toExpr (← fairs)
/-- What a claim about fair requests says that holds: the properties, and the requests. -/
private def kept : Elab.Term.TermElabM (List Occurrence × List Occurrence) := do
  if let some ⟨_, .holds ps ks⟩ ← behaving then return (ps,ks)
  let some ⟨_, _, .holds ps ks⟩ ← fairly | throwError "no fair request holds"
  return (ps,ks)
elab "keptProperties%" : term => return toExpr (← kept).1
elab "keptRequests%" : term => return toExpr (← kept).2
/-- The request at one of those places, and what it runs. -/
elab "keptAt% " i:num : term => do
  let some k := (← kept).2[i.getNat]? | throwError "no such request"
  return toExpr k
private def judgedAt (k : Occurrence) (c : F0.V11.FairContext) : Elab.Term.TermElabM F0.V11.FairRefined := do
  let some f := c.at_ k | throwError "a request that is not judged"
  return f
elab "keptOf% " i:num : term => do
  let some k := (← kept).2[i.getNat]? | throwError "no such request"
  let c ← if (← broadly).isSome then return toExpr (← judgedAt k (← behaviorContext).fair) else
    readable "fair refinement" (F0.V11.readF (← input) (← model))
  return toExpr (← judgedAt k c)
elab "clauseAt%" : term => return toExpr (← clause).1
elab "clausePlace%" : term => return toExpr (← clause).2.1
elab "clauseOn%" : term => return toExpr (← clause).2.2
/-- Every property of the source, with what becomes of it. -/
elab "answers%" : term => return toExpr (← answers)
/-- The properties that hold, in the order of the source. -/
elab "holding%" : term => do
  if let some ⟨_, _, .holds ks _⟩ ← recalling then return toExpr ks
  if let some ⟨_, _, _, .holds ks _ _⟩ ← forking then return toExpr ks
  let some ⟨_, .holds ks⟩ ← judged | throwError "no property holds"
  return toExpr ks
/-- The property at one of those places. -/
private def heldAt (i : Nat) : Elab.Term.TermElabM Occurrence := do
  let ks ← match ← behaving, ← judged, ← recalling, ← forking with
    | some ⟨_, .holds ks _⟩, _, _, _ | _, some ⟨_, .holds ks⟩, _, _ | _, _, some ⟨_, _, .holds ks _⟩, _
    | _, _, _, some ⟨_, _, _, .holds ks _ _⟩ => pure ks
    | _, _, _, _ => throwError "no property holds"
  let some k := ks[i]? | throwError "no such property"
  return k
elab "holdingAt% " i:num : term => do return toExpr (← heldAt i.getNat)
/-- What is judged of that property, under the fairness used by the claim. -/
elab "askedOf% " i:num : term => do
  let k ← heldAt i.getNat
  let c ← if (← behaving).isSome then pure (← behaviorContext).temporal else
    readable "properties" (F0.V11.readT (← input) (← model))
  let some j := c.at_ k | throwError "a property that is not judged"
  return toExpr j
/-- `recallingOf% t`: the properties of the past and the deadlines, beside what `t` says of the older ones. -/
elab "recallingOf% " t:term : term => do
  let c ← readable "the past" (F0.V11.readP (← input) (← model))
  return mkApp2 (mkConst ``F0.V11.PastContext.mk) (← Elab.Term.elabTerm t (some (mkConst ``F0.V11.TemporalContext)))
    (toExpr c.judged)
/-- Each of those with what it asks. -/
elab "timed%" : term => return toExpr (← timed)
/-- Those that hold, and the one at a place among them. -/
private def recalled : Elab.Term.TermElabM (List Occurrence) := do
  if let some ⟨_, _, _, .holds _ ps _⟩ ← forking then return ps
  let some ⟨_, _, .holds _ ps⟩ ← recalling | throwError "no property of the past holds"
  return ps
elab "recalled%" : term => return toExpr (← recalled)
elab "recalledAt% " i:num : term => do
  let some k := (← recalled)[i.getNat]? | throwError "no such property"
  return toExpr k
/-- `branchingOf% p`: the properties of branching time, beside what `p` says of the older ones. -/
elab "branchingOf% " p:term : term => do
  let c ← readable "branching time" (F0.V11.readW (← input) (← model))
  return mkApp2 (mkConst ``F0.V11.BranchContext.mk) (← Elab.Term.elabTerm p (some (mkConst ``F0.V11.PastContext)))
    (toExpr c.judged)
elab "forked%" : term => return toExpr (← branched)
/-- Those that hold, and the one at a place among them. -/
private def forkHolding : Elab.Term.TermElabM (List Occurrence) := do
  let some ⟨_, _, _, .holds _ _ bs⟩ ← forking | throwError "no property of branching time holds"
  return bs
elab "forkHolding%" : term => return toExpr (← forkHolding)
elab "forkAt% " i:num : term => do
  let some k := (← forkHolding)[i.getNat]? | throwError "no such property"
  return toExpr k
/-- The one that fails, and what shows it. -/
private def forkFailing : Elab.Term.TermElabM (Occurrence × F0.V11.Failing) := do
  let some ⟨_, _, _, .refuted k e⟩ ← forking | throwError "no property of branching time fails"
  return (k,e)
elab "forkFailing%" : term => return toExpr (← forkFailing).1
elab "forkShown%" : term => return toExpr (← forkFailing).2
/-- `chancesOf% w`: the properties about chances, beside what `w` says of those of branching time. -/
elab "chancesOf% " w:term : term => do
  let c ← readable "chances" (F0.V11.readD (← input) (← model))
  return mkApp2 (mkConst ``F0.V11.ProbContext.mk) (← Elab.Term.elabTerm w (some (mkConst ``F0.V11.BranchContext)))
    (toExpr c.judged)
elab "chancePlaces%" : term => return toExpr ((← questioned).map (·.1))
/-- Those that hold, and the one at a place among them. -/
private def chanceHolding : Elab.Term.TermElabM (List Occurrence) := do
  let some ⟨_, _, .holds qs⟩ ← chancing | throwError "no property about chances holds"
  return qs
elab "chanceHolding%" : term => return toExpr (← chanceHolding)
elab "chanceAt% " i:num : term => do
  let some k := (← chanceHolding)[i.getNat]? | throwError "no such property"
  return toExpr k
/-- The one that fails, and the start where it does. -/
private def chanceFailing : Elab.Term.TermElabM (Occurrence × V) := do
  let some ⟨_, _, .refuted k v⟩ ← chancing | throwError "no property about chances fails"
  return (k,v)
elab "chanceFailing%" : term => return toExpr (← chanceFailing).1
elab "chanceStart%" : term => return toExpr (← chanceFailing).2
/-- `confiningOf% r`: the one fairness and every property, beside what `r` says of the refinements. -/
elab "confiningOf% " r:term : term => do
  let c ← readable "properties within constraints" (F0.V11.readQ (← input) (← model))
  return mkAppN (mkConst ``F0.V11.ConfinedContext.mk)
    #[← Elab.Term.elabTerm r (some (mkConst ``F0.V11.RefineContext)), toExpr c.model, toExpr c.standings, toExpr c.judged]
/-- Every property with what becomes of it within the constraints. -/
elab "bounds%" : term => return toExpr (← bounds)
/-- Those that hold there, and the one at a place among them. -/
private def confinedKept : Elab.Term.TermElabM (List Occurrence) := do
  let some ⟨_, _, .holds ks⟩ ← confining | throwError "no property holds within the constraints"
  return ks
elab "boundsKept%" : term => return toExpr (← confinedKept)
elab "boundAt% " i:num : term => do
  let some k := (← confinedKept)[i.getNat]? | throwError "no such property"
  return toExpr k
elab "exitAt%" : term => return toExpr (← exit_).1
elab "exitOn%" : term => return toExpr (← exit_).2
elab "roundAt%" : term => return toExpr (← round).1
elab "roundOn%" : term => return toExpr (← round).2
elab "missedAt%" : term => return toExpr (← miss).1
elab "missedOn%" : term => return toExpr (← miss).2.1
elab "missedBy%" : term => return toExpr (← miss).2.2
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
elab "hiddenRoles%" : term => do
  let some roles ← hiddenRoles (← claimed) | throwError "no hidden roles"
  return toExpr roles
elab "scope%" : term => return scopeExpr (← claimed).omitted
/-- The scope and the constraints at their places in the source. -/
elab "sourceScope%" : term => return scopeExpr (← settled (← claimed)).omitted
elab "sourceSlots%" : term => return toExpr (← settled (← claimed)).constraints
/-- The step properties, the requests and the request that fails, likewise. -/
elab "sourceListing%" : term => do
  return toExpr (← placed "a setting" (ComposeStatementV11.listingAt (← normal) (← steps)))
elab "sourceStandings%" : term => do
  let some os ← asked | throwError "this claim lists no requests"
  return toExpr (← placed "a request" ((os.map RefineStatementV11.Obligation.brief).mapM
    (ComposeStatementV11.standingAt (← normal))))
elab "sourceFailure%" : term => do
  let some (.map f) := (← shown).1 | throwError "no request fails"
  return toExpr (← placed "a failure" ((← normal).failure f))

/-- The lists and the outcome of a claim by the one reading of the fairness, likewise. -/
elab "sourceLists%" : term => do
  return toExpr (← placed "a property or a clause" (PlacedBehaviorStatementV11.listsAt (← normal) (← lists)))
elab "sourceKeptProperties%" : term => do
  return toExpr (← placed "a property" ((← kept).1.mapM (PlacedBehaviorStatementV11.entryAt (← normal) "properties")))
elab "sourceKeptRequests%" : term => do return toExpr (← placed "a request" ((← kept).2.mapM (← normal).request))
elab "sourceFailingAt%" : term => do
  return toExpr (← placed "a property" (PlacedBehaviorStatementV11.entryAt (← normal) "properties" (← lasso).1))
elab "sourceClauseAt%" : term => do return toExpr (← placed "a request" ((← normal).request (← clause).1))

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
  receipt : Receipt
  model : String
  semantics : String
  strategy : String
  assumptions : List (F0.V11.Occurrence × String)
  omitted : List Setting
  outcome : F0.V11.AssumeOutcome

instance : ToJson AssumePacket where
  toJson p := .mkObj [("receipt",toJson p.receipt), ("model",p.model), ("semantics",p.semantics),
    ("strategy",p.strategy), ("assumptions",toJson (p.assumptions.map fun (at_, name) =>
      Json.mkObj [("position",at_.position), ("index",at_.index), ("name",name)])),
    ("omitted",toJson p.omitted), ("outcome",toJson p.outcome)]

/-- The packet that the inputs and an outcome give. -/
def assumePacket (out : F0.V11.AssumeOutcome) : IO AssumePacket := do
  let c ← assumed
  return ⟨← receipt .assumptions,← model,"v1.1","assumptions",c.assumptions.map AssumeStatementV11.entry,AssumeStatementV11.uncovered c,out⟩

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

namespace ContinuationStatementV11
open F0.V11

def good (c : TemporalContext) (ways : Map Way) (v : V) : Bool :=
  c.fairness.answered v && c.goesOn ways v

theorem checked {c : TemporalContext} {ways} {all : Tree}
    (reached : ∀ v, Reached c.base v → all.Mem v) (each : EachState (good c ways) all) : Checked c := by
  have both := fun v (r : Reached c.base v) => Bool.and_eq_true_iff.mp
    (show (c.fairness.answered v && c.goesOn ways v) = true from Tree.every_mem each (reached v r))
  have on : ∀ v, Reached c.base v → c.goesOn ways v = true := fun v r => (both v r).2
  intro v r
  refine ⟨Fairness.answered_iff.mp (both v r).1, ?_⟩
  have here := on v r
  cases found : ways.find v with
  | none => simp [TemporalContext.goesOn, TemporalContext.goesOnWith, found] at here
  | some y => exact goes_on_sound on _ v y r found (Nat.le_refl _)

end ContinuationStatementV11

namespace Report
open Lean F0.V11

/-- Read the entry independently of Rust. Only the requested index selects evidence.
The caller compares every field, including both list indices, with the request. -/
def projectedRank : IO (Rankings × Ranked) := do
  let k ← IO.ofExcept (Json.parse (← IO.FS.readFile "projected-index.json") >>= fromJson? (α := Nat))
  let .ok pair := RankingStatementV11.Eventually.read (← source) (← model) k
    | throw (IO.userError "unsupported eventuality ranking")
  return pair

def projectedReceipt (rs : Rankings) (s : RankSource) (claim : Name) : IO Json := do
  let selection := Json.mkObj [("model", ← model), ("fairness", rs.fairness), ("properties", rs.properties),
    ("property_index", rs.listed.idxOf s.property), ("position", rs.position), ("index", s.index),
    ("property", s.property), ("eventuality", s.to_), ("rank", s.rank), ("helper", s.helper)]
  return .mkObj [("request", ← IO.FS.readFile "request"), ("selection", selection), ("statement", claim.toString)]

end Report

namespace Report.Projected
open Lean Elab F0.V11 RankingStatementV11.Eventually

/-- Recheck the closure for the rank. Membership is an upper bound on reachability,
so it suffices for universal obligations but cannot witness a failed decrease. -/
def covered (c : Context) (vs : List V) : Bool :=
  c.base.starts.all (fun v => !admitted c none v || mem v vs) &&
    vs.all fun v => (c.base.edges v).all fun w => !admitted c (some v) w || mem w vs

theorem within {c vs} (ok : covered c vs = true) {v} (h : c.Within v) : v ∈ vs := by
  simp only [covered, Bool.and_eq_true, List.all_eq_true] at ok
  induction h with
  | start start allowed =>
    have first := admitted_iff.mpr allowed
    exact mem_iff.mp (by simpa [first] using ok.1 _ start)
  | step _ edge allowed ih =>
    have step := admitted_iff.mpr allowed
    exact mem_iff.mp (by simpa [step] using ok.2 _ ih _ edge)

def moves (r : Ranked) (c : Context) (v : V) : List V :=
  match r.after c v with | .ok ws => ws.filter (!v.same ·) | _ => []

theorem moves_iff {r c v w} : w ∈ moves r c v ↔ r.Moves c v w := by
  unfold moves Ranked.Moves
  cases r.after c v with
  | ok ws =>
    simp only [List.mem_filter, Bool.not_eq_true', SourceSem.Res.ok.injEq, exists_eq_left', and_comm (b := w ∈ ws)]
    refine and_congr_right fun _ => ?_
    rw [← Bool.not_eq_true, same_iff]
  | _ => simp

def waits (r : Ranked) (v : V) : Bool := r.says r.to_ v == .ok false

def decreases (r : Ranked) (c : Context) (v w : V) : Bool :=
  if admitted c (some v) w && waits r v && waits r w then
    match r.rankAt v, r.rankAt w with
    | .ok x, .ok y => decide (y ≤ x) && (!mem w (moves r c v) || decide (y < x))
    | _, _ => false
  else true

def checks (r : Ranked) (c : Context) (v : V) : Bool :=
  let ws := moves r c v
  (match r.says r.to_ v with | .ok _ => true | _ => false) &&
    (match r.after c v with | .ok _ => true | _ => false) &&
    (!waits r v || match r.rankAt v with | .ok z => decide (0 ≤ z) | _ => false) &&
    (ws.all fun w => mem w (c.base.edges v)) &&
    ((waits r v || !ws.isEmpty) == false || ws.any fun w => admitted c (some v) w) &&
    (c.base.edges v).all (decreases r c v)

theorem owes {r c vs} (all : covered c vs = true) (valid : vs.all (checks r c) = true)
    (region : ∀ v, c.Within v → r.says r.from_ v = .ok true) : r.Owes c := by
  have atState := fun v (h : c.Within v) => List.all_eq_true.mp valid v (within all h)
  simp only [checks, Bool.and_eq_true, List.all_eq_true] at atState
  have enabled : ∀ v, c.Within v → (waits r v || !(moves r c v).isEmpty) = true → r.Enabled c v := by
    intro v h required
    have test := (atState v h).1.2
    rw [required] at test
    obtain ⟨w, hw, ok⟩ := List.any_eq_true.mp (by simpa using test :
      (moves r c v).any (fun w => admitted c (some v) w) = true)
    exact ⟨w, moves_iff.mp hw, admitted_iff.mp ok⟩
  constructor
  · intro v h
    have ok := (atState v h).1.1.1.1.1
    split at ok
    · exact ⟨_, _, region v h, by assumption⟩
    · contradiction
  · intro v h
    have ok := (atState v h).1.1.1.1.2
    split at ok
    · exact ⟨_, by assumption⟩
    · contradiction
  · intro v h waiting
    have ok := (atState v h).1.1.1.2
    simp only [waits, waiting.2, beq_self_eq_true, Bool.not_true, Bool.false_or] at ok
    split at ok
    · exact ⟨_, by assumption, of_decide_eq_true ok⟩
    · contradiction
  · intro v h waiting
    exact enabled v h (by simp [waits, waiting.2])
  · intro v w h step before after
    have ok := (atState v h).2 w step.1
    simp only [decreases, admitted_iff.mpr step.2, waits, before.2, after.2, beq_self_eq_true,
      Bool.true_and, ite_true] at ok
    split at ok
    · obtain ⟨le, lt⟩ := Bool.and_eq_true_iff.mp ok
      refine ⟨_, _, by assumption, by assumption, of_decide_eq_true le, fun help => ?_⟩
      simpa [mem_iff.mpr (moves_iff.mpr help.1)] using lt
    · contradiction
  · exact fun _ _ h step _ => .inl (region _ (.step h step.1 step.2))
  · exact fun v w h move => mem_iff.mp ((atState v h).1.1.2 w (moves_iff.mpr move))
  · rintro v h ⟨w, move⟩
    have ne : moves r c v ≠ [] := List.ne_nil_of_mem (moves_iff.mpr move)
    exact enabled v h (by simp [ne])

/-- The search proposes a path only. The kernel checks its start, every step and both
endpoints of the failed edge against the model, helper and constraints. -/
structure Path where
  steps : List V
  before : V
  after : V
  deriving ToExpr

def witness (r : Ranked) (c : Context) (fuel : Nat) : Option Path := Id.run do
  let mut seen := compact (c.base.starts.filter (admitted c none))
  let mut todo := seen.map fun s => (s, ([] : List V))
  for _ in [:fuel] do
    let (v, path) :: rest := todo | return none
    todo := rest
    for w in c.base.edges v do
      if checkEdge r c v w then return some ⟨path, v, w⟩
      if admitted c (some v) w && !mem w seen then
        seen := w :: seen
        todo := (w, v :: path) :: todo
  return none

-- The duplicate start must not spend the second state's fuel. Only 1 → 0 changes state.
#guard
  let prog : Prog := ⟨[.lit (.bool true), .lit (.bool false), .lit (.int 0)], [.ret (.lit (.int 0))], []⟩
  let r : Ranked := ⟨⟨0, "live", "always", "done", "flat", "step"⟩, prog, 0, 1, 2, 0⟩
  let c : Context := ⟨⟨.full, prog, 0, [], .int, false, false, none, [.int 0, .int 0, .int 1]⟩, []⟩
  match witness r c 2 with
  | some ⟨[], .int 1, .int 0⟩ => true
  | _ => false

theorem reachable {c : Context} {p : Path}
    (walk : legal c.base (p.before :: p.steps) = true)
    (allowed : c.passes (p.before :: p.steps) = true) : c.Within p.before :=
  path_within (legal_sound walk).1 allowed

elab "eventualRank%" : term => return toExpr (← Report.projectedRank)
elab "rankPath%" : term => do
  let some p := witness (← Report.projectedRank).2 (← Report.context) (← certificate "cert.json").states.length
    | throwError "missing failed decrease"
  return toExpr p

/-- Compiled before rebind%. The original theorem and all of its omissions stay in force. -/
elab "projectRank% " job:ident : command => do
  unless (← Report.statement) == .source && (← Report.composed).isNone && (← Report.expanded).isNone &&
      (← Report.shown).1.isNone && (← IO.FS.readFile "consent") == "yes" do
    throwError "expected projected state safety"
  let (_, r) ← Report.projectedRank
  let c ← Report.context
  let vs := (← certificate "cert.json").states
  let bad := witness r c vs.length
  let root := mkIdent `Job.projectedRank
  let bound := mkIdent `Job.rankBound
  let selected := mkIdent `Job.eventualRank
  let ctx := mkIdent `Job.rankContext
  let states := mkIdent `Job.rankStates
  let closed := mkIdent `Job.rankClosed
  Command.elabCommand (← `(command| def $selected:ident : Rankings × Ranked := eventualRank%))
  Command.elabCommand (← `(command| def $ctx:ident : Context := contextOf%))
  Command.elabCommand (← `(command| def $states:ident : List V := trace% "cert.json"))
  Command.elabCommand (← `(command| theorem $closed:ident : covered $ctx $states = true := kernel_rfl%))
  Command.elabCommand (← `(command|
    theorem $bound:ident : RankingStatementV11.Eventually.Bound (inputGraph% "graph.json") modelName%
        scope% slots% (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) ($selected).1 ($selected).2 $ctx :=
      ⟨(by intro h; cases h), $job, kernel_rfl%, kernel_rfl%, fun v h =>
        List.all_eq_true.mp (show List.all $states (fun w => ($selected).2.says ($selected).2.from_ w == .ok true) = true
          from kernel_rfl%) v (within $closed h) |> eq_of_beq⟩))
  if bad.isSome then
    let path := mkIdent `Job.rankWitness
    Command.elabCommand (← `(command| def $path:ident : Path := rankPath%))
    Command.elabCommand (← `(command|
      theorem $root:ident : Failed (inputGraph% "graph.json") modelName% scope% slots%
          (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) ($selected).1 ($selected).2 $ctx
          ($path).before ($path).after :=
        ⟨$bound, checkEdge_sound (reachable (p := $path) kernel_rfl% kernel_rfl%) kernel_rfl%⟩))
  else
    Command.elabCommand (← `(command|
      theorem $root:ident : Certified (inputGraph% "graph.json") modelName% scope% slots%
          (SourceStatementV11.pendingOf (inputGraph% "graph.json") modelName%) ($selected).1 ($selected).2 $ctx :=
        certify $bound (owes $closed kernel_rfl% ($bound).region)))

end Report.Projected
