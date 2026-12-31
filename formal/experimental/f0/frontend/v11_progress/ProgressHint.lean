import ProgressWindowSym
import ProgressGuardHint
import ProgressRead
import RankHint
import ProgressSplit

/-!
# A writer for the certificates of `ProgressSym`

    <graph> <model> <hint graph> <hint model> <cert.json> <proposal.json> <out> [option=number ...]

`cert.json` is what `SymHint` wrote for the safety of the model, from the same hint and options. The proposal is what an
automatic proposer has to give, and nothing else is asked of it:

    {"measures": [{"property": 0, "part": 0, "region": "State::f", "rank": "State::g", "helper": "State::h"}]}

There is one entry for each duty that something comes true later. `property` counts the properties of the model from 0, and
`part` the parts of that property (`Form.conjuncts`). The names are functions of one state in the hint's source: `region`
gives a Boolean, `rank` an integer and `helper` the place of a clause in the fairness of the model, counted from 0. A number
in the place of a name is a function that gives it everywhere. Without `region` every state is in it, unless
`usePremise` asks to try the duty's own premise as the region. Entry and preservation still have to pass.
An alternative entry [property, part, finish, open] in `windows` gives the indices of two clauses.
On retries, `measuresFirst` puts the same fair action checks after all the measures.

From this the writer finds the case analysis with the search of `SymHint`. Nothing here is trusted and no proof may import it.
-/

namespace F0.V11.Sym.Make
open Lean Surface
open F0.V11.Progress (Reason Opening Serve Measure Duty coreAt on readyCore fallCore dutyOf tells reasons enters
  served answered oneGoal differ Opportunity opportunity preserveCore)
abbrev PRest := F0.V11.Progress.Rest

instance : Enc Reason := ⟨fun
  | .same => at_ 0 [] | .past t => at_ 1 [enc t] | .goal t => at_ 2 [enc t] | .measured t => at_ 3 [enc t]⟩
instance : Enc PRest := ⟨fun
  | .past t => at_ 0 [enc t] | .away t => at_ 1 [enc t] | .ready k t ps => at_ 2 [enc k, enc t, enc ps]⟩
instance : Enc Opening := ⟨fun | .vacuous t => at_ 0 [enc t] | .now t => at_ 1 [enc t] | .inside t => at_ 2 [enc t]⟩
instance : Enc Serve := ⟨fun | .same => at_ 0 [] | .path ps => at_ 1 [enc ps]⟩
instance : Enc Measure := ⟨fun r => at_ 0 [enc r.region, enc r.rank, enc r.helper]⟩
instance : Enc Opportunity := ⟨fun
  | .same => at_ 0 [] | .past t => at_ 1 [enc t] | .goal t => at_ 2 [enc t]
  | .first ps => at_ 3 [enc ps] | .second ps => at_ 4 [enc ps]⟩

def opportunityWeight : Opportunity → Nat
  | .same => 3
  | .past t | .goal t => 3 + Total.weight t
  | .first ps | .second ps => 10 + ps.length

def reasonWeight : Reason → Nat
  | .same => 3
  | .past t | .goal t | .measured t => 3 + Total.weight t
def restWeight : PRest → Nat
  | .past t | .away t => 3 + Total.weight t
  | .ready _ t ps => 10 + ps.length + Total.weight t
def entryWeight : Opening → Nat
  | .vacuous t | .now t | .inside t => 3 + Total.weight t
def serveWeight : Serve → Nat
  | .same => 3
  | .path ps => 10 + ps.length

/-- One way to close a branch: an expression with the value that it has to have. -/
structure Way (α : Type) where
  table : Table
  env : List Sv
  body : Core
  want : Bool
  close : Total → α

def Way.now (w : Way α) (x : Ctx) : Make (Sx Bool) := do
  return ((sev ((← job).T w.table) x.cube budget w.env w.body).bind (Sv.truth x.cube)).bind fun b => .ok (b == w.want)

def Way.go (w : Way α) (x : Ctx) : Make (Option α) := do
  return (← total w.table (some w.want) x budget w.env w.body).map w.close

/-- Close the branch by one of these ways, or go on in the cases of a question that keeps them open. The first way that
is not refuted is also tried part by part. `more` is what else is open. -/
def oneOf {α} (what : String) (x : Ctx) (ways : List (Way α)) (more : List Want) (again : Ctx → Make (Case α)) :
    Make (Case α) := do
  let mut asked := more
  let mut left := []
  for w in ways do
    match ← w.now x with
    | .ok true => if let some a ← w.go x then return .leaf a
    | .need q => asked := asked ++ [q]; left := left ++ [w]
    | _ => pure ()
  if let w :: _ := left then if let some a ← w.go x then return .leaf a
  match ← narrowed x asked with
  | some (m, kids) => .move m <$> kids.mapM fun (y, d) => match d with
    | some d => pure (.move d [])
    | none => again y
  | none =>
    for w in left.drop 1 do if let some a ← w.go x then return .leaf a
    if let some t ← close x then return t.into
    if let some t ← integerSplit x then return t.into
    stop what x

/-- Why a step is in order: `e` is what the measure owes for it. -/
partial def reasoning (what : Ctx → Sv → Make String) (goal : Form Nat) (e : Core) (x : Ctx) (p : Sv) : Make (Case Reason) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let same := x.cube.same sameDepth a s
  if let .ok true := same then return .leaf .same
  oneOf (← what x s) x [⟨.hint, [a, s], e, true, .measured⟩, ⟨.steps, [a], coreAt 0 goal, true, .past⟩,
    ⟨.steps, [s], coreAt 0 goal, true, .goal⟩] (needs same) (reasoning what goal e · p)

partial def preserving (goal : Form Nat) (x : Ctx) (p : Sv) : Make (Case Total) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  oneOf "a step may lose the goal" x [⟨.steps, [a, s], preserveCore goal, true, id⟩] [] (preserving goal · p)

/-- What is lost if a step is in no order: the region, or else the rank. -/
def leaves (r : Measure) (x : Ctx) (s : Sv) : Make String := do
  return match (sev ((← job).T .hint) x.cube budget [s] (on r.region 0)).bind (Sv.truth x.cube) with
    | .ok false => "kept: a step leaves the region"
    | _ => "kept: a step raises the rank"

/-- Why a state is in order by itself. The clause that helps needs a path to another state. -/
partial def resting₁ (f : Fairness) (goal : Form Nat) (r : Measure) (x : Ctx) (s : Sv) : Make (Case PRest) := do
  let j ← job
  let helper := sev (j.T .hint) x.cube budget [s] (on r.helper 0)
  let wants ← IO.mkRef (needs helper)
  let mut ways : List (Way PRest) := [⟨.steps, [s], coreAt 0 goal, true, .past⟩, ⟨.hint, [s], on r.region 0, false, .away⟩]
  let mut what := "enabled: the helper names no clause"
  if let .ok v := helper then if let some (.int k) := v.known x.cube then if let some l := nth f.clauses k.toNat then
    what := s!"enabled: the action of clause {k} may change nothing, or the rank is below 0"
    let other := fun (w : Sv) => (x.cube.same sameDepth s w).bind fun b => .ok !b
    if let some ps ← path f.table x.cube wants (← IO.mkRef 100000) other [] budget [s] (.call l.act [.var 0]) then
      ways := ⟨.hint, [s], readyCore r k.toNat, true, fun t => .ready k.toNat t ps⟩ :: ways
  oneOf what x ways (← wants.get) fun y => resting₁ f goal r y s

/-- Try to change the state with either action. For the check on steps, try the finishing
action at either end instead. Keep questions from both searches for the case split. -/
partial def offering (f : Fairness) (k l : Clause) (goal : Form Nat) (step : Bool) (x : Ctx) (p : Sv) :
    Make (Case Opportunity) := do
  let (a, s) ← if step then do
      let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
      pure (a, s)
    else pure (p, p)
  let same := if step then x.cube.same sameDepth a s else .ok false
  if let .ok true := same then return .leaf .same
  let wants ← IO.mkRef (needs same)
  let fuel ← IO.mkRef 100000
  for (action, v, leaf) in [(k, a, Opportunity.first), (l, s, Opportunity.second)] do
    let other := fun w => (x.cube.same sameDepth v w).bind fun b => .ok !b
    if let some ps ← path f.table x.cube wants fuel other [] budget [v] (.call action.act [.var 0]) then
      return .leaf (leaf ps)
  oneOf "window: the action may stay disabled" x [⟨.steps, [a], coreAt 0 goal, true, .past⟩,
    ⟨.steps, [s], coreAt 0 goal, true, .goal⟩] (← wants.get) (offering f k l goal step · p)

partial def entering₁ (d : Duty) (region : Option Nat) (x : Ctx) (s : Sv) : Make (Case Opening) := do
  let given := d.given.toList.map fun p => (⟨.steps, [s], coreAt 0 p, false, .vacuous⟩ : Way Opening)
  let inside := region.toList.map fun n => (⟨.hint, [s], on n 0, true, .inside⟩ : Way Opening)
  oneOf "entry: neither the goal nor the region" x (inside ++ given ++ [⟨.steps, [s], coreAt 0 d.goal, true, .now⟩]) []
    (entering₁ d region · s)

def serving₁ (c : Context) (x : Ctx) (p : Sv) : Make (Case Serve) := do
  let some (_, [a, s]) := p.fields x.cube | stop "a step is no pair" x
  let lost ← IO.mkRef none
  match ← leading (← IO.mkRef (← job).limit) lost [] c.base.prog [a] (.call c.base.next [.var 0]) (some a) s x with
  | some t => return t.map fun | .same => .same | .path ps => .path ps
  | none => stop "part: a change of a fair action that is no step of next" ((← lost.get).map (·.1) |>.getD x)

partial def answering₁ (atoms : List Nat) (x : Ctx) (s : Sv) : Make (Case (List Total)) := do
  let mut ts := []
  for a in atoms do
    match ← total .steps none x budget [s] (on a 0) with
    | some t => ts := ts ++ [t]
    | none => return ← onward s!"answers: atom {a} may fault" x [] (answering₁ atoms · s)
  return .leaf ts

def pairs₁ {α} (weight : α → Nat) (land : Ctx → Sv → Make (Case α)) (ok : Tables → Sv → Sv → Ctx → α → Bool) : Goal α where
  land
  weight
  holds := fun x s t => do let T := (← job).T; return pairGoal T (ok T) x s t

def ones₁ {α} (weight : α → Nat) (land : Ctx → Sv → Make (Case α)) (ok : Tables → Sv → Ctx → α → Bool) : Goal α where
  land
  weight
  holds := fun x s t => do let T := (← job).T; return oneGoal T (ok T) x s t

/-! ## The proposal -/

/-- A function by name, or its body in the hint program. -/
inductive Given where
  | named (path : String)
  | body (e : Core)

structure Proposed where
  property : Nat
  part : Nat
  region : Given
  rank : Given
  helper : Given
  immediate : Bool

def givenOf (j : Json) (key : String) (default : Option Core := none) : Except String Given :=
  match j.getObjVal? key, default with
  | .ok (.str s), _ => .ok (.named s)
  | .ok (.num ⟨z, 0⟩), _ => .ok (.body (.lit (.int z)))
  | .error _, some e => .ok (.body e)
  | _, _ => .error s!"the proposal has no {key}"

/-- A proposed region and each inline predicate take just the state in variable 0.
Copy the body from this property's table. Its slot can mean something else in another
property or in the hint. Named calls still go through the source linker. -/
def premiseOf (env : Env) (j : JudgedT) (p : Form Nat) : Option Core := do
  let given ← (← dutyOf p).given
  guard (given.atoms.all (· < j.table.funcs.length))
  return F0.V11.Progress.coreWith (fun a =>
    if a < env.funcs.length then .call a [.var 0] else (nth j.table.funcs a).getD .unused) given

def proposalOf (env : Env) (js : List JudgedT) (proposal : Json) : Except String (List Proposed) := do
  let ms ← (← proposal.getObjVal? "measures").getArr?
  ms.toList.mapM fun m => do
    let n ← (← m.getObjVal? "property").getNat?
    let k ← (← m.getObjVal? "part").getNat?
    let region ← match m.getObjVal? "usePremise" with
      | .ok (.bool true) => do
        let some j := nth js n | throw "unknown property"
        let some p := nth j.form.conjuncts k | throw "unknown part"
        let some region := premiseOf env j p | throw "no premise"
        pure (Given.body region)
      | _ => givenOf m "region" (some (.lit (.bool true)))
    pure ⟨n, k, region, ← givenOf m "rank", ← givenOf m "helper",
      (m.getObjVal? "immediate" >>= Json.getBool?).toOption.getD false⟩

/-- The program of the hint's model with the named functions linked as well. Every function keeps its place. -/
def relinked (g : Graph) (m : String) (q : Prog) (source : Env) (proposed : List Proposed) :
    IO (Prog × List (String × Nat)) := do
  let .ok (plan, _) := F0.V11.prepare g m | throw (.userError "the hint does not load")
  let .ok (env, defs, _) := scene plan m | throw (.userError "the hint has no scene")
  let terms := proposed.flatMap fun p => [p.region, p.rank, p.helper]
  let names := terms.filterMap fun | .named s => some s | _ => none
  let calls := terms.flatMap fun | .body e => coreCalls budget e | _ => []
  for (act, n) in calls do
    let table := fun (e : Env) => if act then e.acts else e.funcs
    let some a := nth (table source) n | throw (.userError "unknown source call")
    let some b := nth (table env) n | throw (.userError "missing call in the hint")
    unless a.owner == b.owner && a.item.name.text == b.item.name.text do
      throw (.userError "a premise call moved in the hint")
  let places ← names.mapM fun s => do
    let (o, f) := match s.splitOn "::" with | [o, f] => (o, f) | _ => ("", s)
    match callable env.funcs o f with
    | some (i, _) => pure (s, i)
    | none => throw (.userError s!"the hint has no function {s}")
  let used := fun {α : Type} (xs : List α) (unused : α → Bool) => (xs.zipIdx.filter (!unused ·.1)).map (·.2)
  let roots := (used q.acts (fun | .unused => true | _ => false)).map (true, ·) ++
    (used q.funcs (fun | .unused => true | _ => false)).map (false, ·) ++ places.map fun p => (false, p.2)
  match link env (roots ++ calls) with
  | .ok p => pure ({ p with defs }, places)
  | .error _ => throw (.userError "a function of the proposal does not compile")

/-- A certificate with the pieces that prove it, under its name. -/
def written {α} [Enc α] (weight : α → Nat) (piece : Nat) (name : String) (t : Cert (Case α)) : List (String × Json) :=
  let (run, subs, parts) := inPieces weight piece t
  -- A heavy but indivisible root can exceed the piece weight without producing
  -- any groups. Check that whole root just as for an unsplit small certificate.
  let parts := if subs.isEmpty then [(0, 0, [(0, 0)])] else parts
  [(name, enc (⟨run, subs⟩ : Track α)), (name ++ "Parts", enc parts)]

def ofE {α} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (.userError s!"{what}: {e}")

/-- A span alone does not identify a file in a graph with imports. Keep the setting
and occurrence in that case, without attributing the span to the entry file. -/
private def progressSite (g : Graph) (span : Span) : String :=
  if g.files.length == 1 then s!" at {g.entry} byte {span.lo}" else ""

/-- Only consulted after asks has refused the request. The temporal reader can
distinguish a gap in the fairness from one in a particular property. -/
private def progressRefusal (g : Graph) (model : String) (left : List (String × Nat)) : Option String := do
  let (_, answers) ← (F0.V11.answers g model).toOption
  let a ← answers.find? (·.judged.isNone)
  let k := a.query.at_
  let property := s!"properties@{k.position}[{k.index}]"
  if a.asked == .reduced then return s!"{property} is not judged under symmetry"
  let (setting, gap) ← match a.asked with
    | .unfair gap => do
      let (_, i) ← left.find? (·.1 == "fairness")
      pure (s!"fairness@{i}", gap)
    | .unsupported gap => some (property, gap)
    | _ => none
  let why := match gap with
    | .construct r span => s!"unsupported {r}{progressSite g span}"
    | .name x => s!"unknown name {x}"
    | .frame r => r
    | .fuel => "out of fuel"
  return s!"{setting} is not judged: {why}"

/-- What an automatic proposer may ask of a source: where its steps are, the clauses of its fairness, the parts of its
properties, and which settings a proof has to name. No name decides anything here. -/
def request (graph model out : String) : IO Unit := do
  let g ← graphFile graph
  let (plan, filters) ← ofE "load" (F0.V11.prepare g model)
  let .ok (_, items) := SourceSem.entryItems plan.view.graph | throw (.userError "load: unit")
  let .ok m := SourceSem.selectModel model items | throw (.userError "load: selection")
  let some (e, _) := SourceSem.setting (entriesOf m) "next" | throw (.userError "load: no next")
  let some (owner, next) := SourceSem.pair e | throw (.userError "load: next is no action of a type")
  let (env, _) ← ofE "source" (stateType g model)
  let places := fun (xs : List (String × Nat)) => Json.arr (xs.map fun (k, i) => Json.arr #[.str k, .num i]).toArray
  let left := plan.view.metadata.excluded.map fun
    | (.set k .., i) => (k.text, i)
    | (_, i) => ("?", i)
  let asked := match F0.V11.Progress.asks g model with
    | none => Json.null
    | some (f, js) => .mkObj [("clauses", .arr (f.clauses.map fun l => Json.bool l.strong).toArray),
        ("duties", .arr (js.zipIdx.flatMap fun (j, n) => j.form.conjuncts.zipIdx.map fun (p, k) =>
          let later := match dutyOf p with
            | some d => [("later", Json.bool d.later)]
            | none =>
              let site := match F0.V11.queries plan with
                | .ok qs => (qs[n]?.map fun (q : F0.V11.Query) => progressSite g (SourceSem.exprSpan q.written)).getD ""
                | _ => ""
              let note := s!"properties@{j.at_.position}[{j.at_.index}] part {k} has no progress rule{site}"
              [("later", Json.null), ("readerNote", Json.str note)]
          Json.mkObj ([("property", .num n), ("part", .num k), ("premise", .bool (premiseOf env j p).isSome)] ++ later)).toArray)]
  let note := if asked == Json.null then progressRefusal g model left else none
  -- The place of the step properties. A text says why they have no meaning here, and `null` that there are none.
  let steps := if stepFree g model then Json.null else match judgedOf g model with
    | .ok e => .num e.setting.position
    | .error why => .str why
  let info := Json.mkObj [("owner", owner.text), ("next", next.text), ("omitted", places left),
    ("constraints", places (filters.map (·.setting))), ("steps", steps),
    ("refines", .bool (match requests g model with | .ok [] => false | _ => true)), ("asked", asked)]
  let info := match note with
    | some why => info.mergeObj (.mkObj [("readerNote", .str why)])
    | none => info
  IO.FS.writeFile out (info.compress ++ "\n")

/-- The safety writer can keep an intact source assertion on the model table.
Progress changes that table when following a fair action. Restore the single
clause that hintOf recognized, on the shared hint program, before generating
either certificate. At this point hintOf emits .model only for identical
programs and the clause is exactly the function body with its argument bound. -/
private def sharedPredicates (h : Hint) : Hint := Id.run do
  let mut funcs := h.q.funcs
  let mut preds := []
  for (table, f) in h.preds do
    match table, nth h.q.funcs f with
    | .model, some body =>
      preds := (Table.hint, funcs.length) :: preds
      funcs := funcs ++ [.let_ (.var 0) body]
    | _, _ => preds := (table, f) :: preds
  return { h with q := { h.q with funcs }, preds := preds.reverse }

def progressMain (args : List String) : IO UInt32 := do
  if let "--shared-safety" :: rest := args then
    return ← writeWith id (fun _ _ _ _ => pure []) rest finiteRequests sharedPredicates
  let (shared, args) := match args with
    | "--shared-progress" :: rest => (true, rest)
    | _ => (false, args)
  if let ["request", graph, model, out] := args then
    request graph model out
    return 0
  let graph :: model :: hintGraph :: hintModel :: cert :: proposal :: out :: rest := args
    | throw (.userError "usage: graph model hintGraph hintModel cert proposal out [option=number ...]")
  let opts ← ofE "option" (rest.foldlM Options.read {})
  let g ← graphFile graph
  let c ← stubOf g model
  let hg ← graphFile hintGraph
  let q ← stubOf hg hintModel
  let some init := Loads.initOf g model | throw (.userError "no init")
  let some (f, js) := F0.V11.Progress.asks g model | throw (.userError "asks: a property of the model is not judged")
  let (env, t) ← ofE "source" (stateType g model)
  let input ← ofE "proposal" (Json.parse (← IO.FS.readFile proposal))
  let proposed ← ofE "proposal" (proposalOf env js input)
  let measuresFirst := (input.getObjVal? "measuresFirst" >>= Json.getBool?).toOption.getD false
  let windows : List (List Nat) ← ofE "windows" do
    let .ok w := input.getObjVal? "windows" | pure []
    fromJson? w
  let begin_ ← IO.monoMsNow
  let (pick, v) ← firstStart c init (opts.sets > 0)
  let (shape, sk) ← ofE "skeleton" (opts.stateSkeleton c init pick env t v)
  let (prog, places) ← relinked hg hintModel q.base.prog env proposed
  let (h, labels, _) := hintOf c.base { q.base with prog } shape sk opts.marks
  let h := if shared then sharedPredicates h else h
  let wrote ← ofE "hint" (Json.parse (← IO.FS.readFile cert) >>= (·.getObjVal? "hint"))
  let plain := fun (j : Json) => match j with
    | .arr xs => (xs[1]?, xs[2]?, xs[4]?)
    | _ => (none, none, none)
  if plain wrote != plain (enc h) then throw (.userError "another hint than that of the safety proof")
  -- What is the same everywhere becomes a function at the end of the hint's program.
  let mut funcs := h.q.funcs
  let mut measures : List (Proposed × Measure) := []
  for p in proposed do
    let mut ns := []
    for x in [p.region, p.rank, p.helper] do
      match x with
      | .named s => ns := ns ++ [((places.find? (·.1 == s)).map (·.2)).getD 0]
      | .body e => ns := ns ++ [funcs.length]; funcs := funcs ++ [e]
    let [region, rank, helper] := ns | throw (.userError "a measure has three parts")
    measures := measures ++ [(p, ⟨region, rank, helper⟩)]
  let h := { h with q := { h.q with funcs }, quots := [] }
  let failed ← IO.mkRef none
  let search := fun (h : Hint) (divided : IO.Ref (Option (Int × Atom))) => do
    -- The phase is one in which a quotient gets a cell.
    let base : Job := {
      c, h, names := sk.names, labels := labels.toArray, frames := ← IO.mkRef #[]
      known := ← IO.mkRef (Array.replicate h.preds.length none), limit := opts.limit
      guards := opts.guards, fresh := opts.fresh, log := opts.log > 0, piece := opts.piece
      judged := none, pin := opts.pin, phase := "edges", failed, sets := opts.sets > 0, own := opts.own, divided }
    let views := fun (m s : Prog) => { base with c := { c with base := { c.base with prog := m } }, h := { h with steps := s } }
    let guarded := fun {α : Type} (name : String) (j : Job) (m : Make α) => (try m.run j catch e => do
      if let some (branch, _) ← failed.get then
        IO.FS.writeFile (out ++ ".failure") ((branch.mergeObj (.mkObj [("phase", name)])).pretty ++ "\n")
      throw (.userError s!"{name}: {e}") : IO α)
    let x := source c h
    if let some m ← (dead x).run base then
      throw (.userError s!"the invariant holds nowhere: {(enc m).compress}")
    -- Only the hint table is shared across the fairness, model and property views.
    -- Cache exact refutations of that source suffix for this quotient layout.
    -- Local guards still run first. Starts and conditional invariants have other contexts.
    let checks ← if !x.hyps.isEmpty && F0.V11.Progress.hinted c h then
      pure (some (SourceChecks.mk x.hyps.length (x.hyps.map SourceTest.full) (← IO.mkRef {})))
    else pure none
    let fromSource := fun {α : Type} (g : Goal α) (fuel : Nat) (a : Act) =>
      withReader (fun j => { j with checks }) (acting g x [] fuel [h.shape] a)
    let one := fun {α : Type} (g : Goal α) => fromSource g budget (.ret (.var 0))
    let pair := fun {α : Type} (g : Goal α) (n : Nat) => fromSource g (budget + 1) (paired n)
    -- A rejected measure need not repeat the search for paths of next.
    -- Every complete proposal still needs those paths in its own tables.
    let serve : IO (List (String × Json)) := do
      let mut proofs := []
      for (l, k) in f.clauses.zipIdx do
        let t ← guarded s!"serve{k}" (views f.table f.table)
          (pair (pairs₁ serveWeight (serving₁ c) fun _ => served c) l.act)
        proofs := proofs ++ written serveWeight opts.piece s!"serve{k}" t
      return proofs
    let early ← if measuresFirst then pure none else some <$> serve
    let mut parts : List (String × Json) := []
    let mut shapes := []
    for (j, n) in js.zipIdx do
      let here := views c.base.prog j.table
      let t ← guarded s!"answer{n}" here (one (ones₁ (fun ts => 3 + weights ts) (answering₁ j.form.atoms)
        fun T => answered T j.form.atoms))
      parts := parts ++ written (fun ts => 3 + weights ts) opts.piece s!"answer{n}" t
      let mut duties := []
      for (p, m) in j.form.conjuncts.zipIdx do
        let at_ := s!"{n}x{m}"
        let some d := dutyOf p | throw (.userError s!"duty{at_}: this part of the property has no rule")
        if d.persistent && !d.later && !d.every then
          let cube ← guarded s!"guard{at_}" here (guardCube init d)
          let a : Job := { here with
            h := { here.h with cube }
            frames := ← IO.mkRef #[]
            known := ← IO.mkRef (Array.replicate h.preds.length none) }
          let x := source c a.h
          let t ← guarded s!"guard{at_}" a (acting (admitting d) nothing [] budget [] (.call init []))
          let u ← guarded s!"stay{at_}" a (acting entering x [] budget [a.h.shape] (.call c.base.next [.var 0]))
          let all := F0.V11.Progress.throughout d
          let g := ones₁ entryWeight (entering₁ all none) fun T => enters T all none
          let w ← guarded s!"goal{at_}" a (acting g x [] budget [a.h.shape] (.ret (.var 0)))
          parts := parts ++ [(s!"cube{at_}", enc cube), (s!"frames{at_}", enc (← a.frames.get).toList)] ++
            written admitWeight opts.piece s!"guard{at_}" t ++ written Land.weight opts.piece s!"stay{at_}" u ++
            written entryWeight opts.piece s!"goal{at_}" w
          duties := duties ++ [Json.mkObj [("later", .bool false), ("persistent", .bool true)]]
          continue
        if d.persistent then
          let t ← guarded s!"preserve{at_}" here (pair (pairs₁ Total.weight (preserving d.goal)
            (fun T a s x => tells T .steps true x [a, s] (preserveCore d.goal))) c.base.next)
          parts := parts ++ written Total.weight opts.piece s!"preserve{at_}" t
        if let some [_, _, u, v] := windows.find? (fun w => w[0]? == some n && w[1]? == some m) then
          let some k := nth f.clauses u | throw (.userError "missing finishing clause")
          let some l := nth f.clauses v | throw (.userError "missing opening clause")
          unless d.later && k.strong do throw (.userError "a window needs a later goal and strong fairness")
          let t ← guarded s!"ready{at_}" here (one (ones₁ opportunityWeight (offering f k l d.goal false)
            fun T s => opportunity T f k l d.goal false s s))
          parts := parts ++ written opportunityWeight opts.piece s!"ready{at_}" t
          let t ← guarded s!"open{at_}" (views f.table j.table) (pair (pairs₁ opportunityWeight
            (offering f k k d.goal true) (fun T => opportunity T f k k d.goal true)) l.act)
          parts := parts ++ written opportunityWeight opts.piece s!"open{at_}" t
          let t ← guarded s!"finish{at_}" (views f.table j.table) (pair (pairs₁ reasonWeight
            (reasoning (fun _ _ => pure "window: a change misses the goal") d.goal F0.V11.Progress.no)
            fun T => reasons T d.goal F0.V11.Progress.no) k.act)
          parts := parts ++ written reasonWeight opts.piece s!"finish{at_}" t
          duties := duties ++ [Json.mkObj [("later", .bool true), ("window", .arr #[.num u, .num v])]]
          continue
        let choice := measures.find? fun (p, _) => p.property == n && p.part == m
        if d.later && choice.isNone then throw (.userError s!"duty{at_}: the proposal has no measure for it")
        let measure := choice.bind fun (p, r) => if d.later && !p.immediate then some r else none
        let region := measure.map (·.region)
        let goal := ones₁ entryWeight (entering₁ d region) fun T => enters T d region
        let t ← guarded s!"entry{at_}" here
          (if d.every then one goal else acting goal nothing [] budget [] (.call init []))
        parts := parts ++ written entryWeight opts.piece s!"entry{at_}" t
        if let some r := measure then
          let t ← guarded s!"rest{at_}" here (one (ones₁ restWeight (resting₁ f d.goal r)
            fun T => F0.V11.Progress.rests T f d.goal r))
          parts := parts ++ written restWeight opts.piece s!"rest{at_}" t
          for (l, k) in f.clauses.zipIdx do
            let t ← guarded s!"fall{at_}x{k}" (views f.table j.table) (pair (pairs₁ reasonWeight
              (reasoning (fun _ _ => pure s!"falls: a step of clause {k} does not lower the rank") d.goal (fallCore r k))
              fun T => reasons T d.goal (fallCore r k)) l.act)
            parts := parts ++ written reasonWeight opts.piece s!"fall{at_}x{k}" t
          let t ← guarded s!"near{at_}" here (pair (pairs₁ reasonWeight
            (reasoning (leaves r) d.goal (F0.V11.Progress.nearCore r))
            fun T => reasons T d.goal (F0.V11.Progress.nearCore r)) c.base.next)
          parts := parts ++ written reasonWeight opts.piece s!"near{at_}" t
        duties := duties ++ [Json.mkObj [("later", .bool d.later), ("measure", (measure.map enc).getD .null)]]
      shapes := shapes ++ [Json.mkObj [("position", j.at_.position), ("index", j.at_.index),
        ("parts", .arr (j.form.parts.map fun p => Json.str (match p with
          | .initial => "initial" | .invariant => "invariant" | .live => "live")).toArray), ("duties", .arr duties.toArray)]]
    let paths ← match early with
      | some paths => pure paths
      | none => serve
    pure (paths ++ parts ++ [("properties", Json.arr shapes.toArray)])
  let mut h := h
  let mut result := none
  while result.isNone do
    let divided ← IO.mkRef none
    try result := some (← search h divided)
    catch e =>
      let some q ← divided.get | throw e
      h := { h with quots := h.quots ++ [q] }
  let some parts := result | throw (.userError "no certificate")
  let clauses := f.clauses.map fun l => Json.arr #[.bool l.strong, l.act]
  IO.FS.writeFile out ((Json.mkObj ([("model", Json.str model), ("program", enc h.q), ("quots", enc h.quots),
    ("clauses", Json.arr clauses.toArray)] ++ parts)).compress ++ "\n")
  IO.println s!"progress\t{(← IO.monoMsNow) - begin_}"
  return 0

end F0.V11.Sym.Make
