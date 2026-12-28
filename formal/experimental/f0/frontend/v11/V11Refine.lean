import V11Step

/-!
# Refinement maps

`refines = [spec via map]` asks that the model, seen through `map`, is a behavior of `spec`. The state
semantics leaves each request pending, and that does not change: a request is judged here, beside
what `readS` gives.

As in the Rust lowering and engine (`lower/refine.rs`, `search.rs`):

- every start maps to a start of the spec, also one that a constraint excludes;
- the map has a value at every start, at every state within the constraints and at every raw successor
  of one, and the spec's `next` runs from that image without a fault in any branch. It may give no state;
- every raw step leaves the image unchanged or is a step of the spec, also one to a state that a
  constraint excludes, and one to a state that another step reaches;
- the constraints, the invariants and the step properties come first, then the requests in list order.
  A map or a spec that faults anywhere on a step or a start is no verdict on it, for any request.

Only the spec's `init` and `next` are read. No invariant, deadlock policy or request of a model that
has this spec is. A spec with fairness asks for more than this file has, so its request stays open.

This file is a part of the statement. What checks a certificate is in `V11RefineCert`, and nothing here
may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## The requests of the source -/

/-- Which request: the position of the setting in the model, and the place in its list, from 0. Two
requests of the same spec and map differ here, and nothing else identifies a request. -/
structure Occurrence where
  position : Nat
  index : Nat
  deriving DecidableEq

/-- One request with all that it names. -/
structure Request where
  at_ : Occurrence
  /-- As the source writes it, before any name is resolved. -/
  written : Refinement
  /-- With its names resolved, the spec that it names, and the map with its body. -/
  pending : Pending
  /-- The state type of the spec, and its two actions with their bodies. -/
  target : String
  init : FnItem
  next : FnItem
  /-- The files that declare the spec, the map and the two actions. -/
  specFile : String
  mapFile : String
  initFile : String
  nextFile : String

/-- The one file that declares method `f` of `owner`. The linker says where each item came from. -/
def fileOf (r : F0.Modules.Result) (owner : String) (f : FnItem) : Except String String := do
  let [u] := r.graph.files | throw "refinement unit"
  unless r.files.length == u.ast.items.length do throw "refinement provenance"
  let [file] := (r.files.zip u.ast.items).flatMap (fun
    | (file, .impl i) => if i.ty.text == owner then
        (i.items.filter fun h => h.name.text == f.name.text && h.span == f.span).map fun _ => file else []
    | _ => []) | throw "refinement provenance"
  return file

/-- The action that a spec sets, from the items of the model. -/
def specAction (items : List Item) (s : SpecItem) (key : String) : Except String FnItem := do
  let some (e, _) := setting s.entries key | throw "missing action"
  let some (o, f) := SourceSem.pair e | throw "action path"
  methodAt items o.text f.text

/-- `w` is a request as written, and `x` the same one resolved. `obligation` makes the checks of the Rust
lowering: one spec of that name, and a map from the state of the model to that of the spec. -/
def request (items : List Item) (r : F0.Modules.Result) (owner : String) (at_ : Occurrence)
    (w x : Refinement) : Except String Request := do
  let p ← obligation items r.specs owner at_.position x
  unless w.span == x.span && w.spec.span == x.spec.span && w.map.span == x.map.span do
    throw "refinement source"
  let [(specFile, _)] := r.specs.filter (·.2.name.text == p.target.name.text) | throw "target spec"
  let target ← endpoints items p.target.entries
  let init ← specAction items p.target "init"
  let next ← specAction items p.target "next"
  return { at_, written := w, pending := p, target, init, next, specFile
           mapFile := ← fileOf r owner p.mapping
           initFile := ← fileOf r target init
           nextFile := ← fileOf r target next }

/-- The requests from place `k` on. Different lengths are refused, so none can be lost. -/
def requestsFrom (items : List Item) (r : F0.Modules.Result) (owner : String) (i : Nat) :
    Nat → List Refinement → List Refinement → Except String (List Request)
  | _, [], [] => .ok []
  | k, w :: ws, x :: xs => do
    let q ← request items r owner ⟨i, k⟩ w x
    let rest ← requestsFrom items r owner i (k + 1) ws xs
    return q :: rest
  | _, _, _ => throw "refinement source"

/-- The requests that the source writes for model `m`, or for the base that it takes them from. -/
def writtenRequests (g : Graph) (m : String) : Except String (List Refinement) := do
  let some f := g.files.find? (·.path == g.entry) | throw "refinement source"
  let models := f.ast.items.filterMap fun | .model x => some x | _ => none
  let some x := models.find? (·.name.text == m) | throw "refinement source"
  let es ← F0.Modules.inherited models x models.length
  match es.filterMap fun | .refines rs _ => some rs | _ => none with
  | [rs] => return rs
  | _ => throw "refinement source"

/-- Each `refines` setting of a model with its position. -/
def refinesOf (es : List ModelEntry) : List (List Refinement × Nat) :=
  es.zipIdx.filterMap fun
    | (.refines rs _, i) => some (rs, i)
    | _ => none

/-- Every request of model `m` in source order. They are read again from the graph, by the same linker as
the plan of `prepare`. By `requests_pending` they are what that plan leaves pending. -/
def requests (g : Graph) (m : String) : Except String (List Request) := do
  let (linked, _, items, es) ← canonical g m
  match refinesOf es with
  | [] => return []
  | [(rs, i)] => do
    let .ok r := linked.result g m | throw "refinement link"
    let owner ← endpoints items es
    let ws ← writtenRequests g m
    requestsFrom items r owner i 0 ws rs
  | _ => throw "duplicate refinement setting"

/-! ## Which requests are judged -/

/-- What a result judges. Both are about the states and the step properties. -/
inductive Route where
  /-- Every request without fairness whose spec has a meaning here. -/
  | finite
  /-- No request. A proof by induction over the states alone takes this one. -/
  | states
  deriving DecidableEq

/-- What the route makes of a request. Every other answer than `selected` leaves it open. -/
inductive Standing where
  | selected
  /-- The spec states a fairness condition. -/
  | fair
  /-- The elaborator has no meaning for something that the map or the spec reaches. -/
  | unsupported (why : Gap)
  /-- The route judges no request. -/
  | unasked
  deriving DecidableEq

structure Obligation where
  request : Request
  standing : Standing

/-- A judged request. Its functions run on a table of their own, compiled against the declarations of
the model. So a state of the model is a value of the map's parameter as it stands. -/
structure Refined where
  at_ : Occurrence
  table : Prog
  /-- The map, by its place among the functions. -/
  map : Nat
  /-- The spec's actions, by their places among the actions. -/
  init : Nat
  next : Nat
  /-- The spec's state type, by its place among the declarations. -/
  image : Nat

/-- An empty list of conditions is no fairness. -/
def isFair (s : SpecItem) : Bool :=
  s.entries.any fun
    | .set _ (.mk (.seq []) _) _ => false
    | e => sets ["fairness"] e

/-- What the loader reads model `m` against: the environment, the constructors and the state type. The
constants are within their ranges and the assumptions hold, as in `loadWith`. -/
def scene (plan : Plan) (m : String) : Load (Env × Defs × String) := do
  let (_, all) ← Load.of (ofRes (entryItems plan.view.graph))
  let items := all.filter (!isTest ·)
  let model ← Load.of (ofRes (selectModel m items))
  let es := entriesOf model
  let (gs, env) ← environment items es
  let defs ← Load.of (defsOf env)
  constBounds defs gs env.consts
  let some (e, _) := setting es "init" | .gap (.frame "init")
  let some (o, _) := SourceSem.pair e | .gap (.frame "init")
  let asms ← Load.of <| do
    (← listAt es "assumptions").mapM fun e => match SourceSem.bare e with
      | some f => functionNamed env "" f.text
      | none => throw (.frame "assumption name")
  let linked ← Load.of (linkModel env (asms.map (false, ·)))
  assumptions { linked with defs } 0 asms
  return (env, defs, o.text)

/-- The map, the two actions and the spec's state type, by their places in the environment. The checks
are those of the Rust lowering, on types: `fn(self) -> S`, `action() -> S` and `action(self) -> S`. Each is
the declaration that the request has, by its span as well as its name. -/
def entryPoints (env : Env) (owner : String) (q : Request) : M (Nat × Nat × Nat × Nat) := do
  let some image := declAt env q.target | throw (.name q.target)
  let .struct _ ← decl env image | throw (.frame "refinement state")
  let some (map, f) := callable env.funcs owner q.pending.mapping.name.text
    | throw (.name q.pending.mapping.name.text)
  let t ← result env owner f
  unless f.span == q.pending.mapping.span && f.params.isEmpty && f.selfParam.any (·.mode == .move) &&
      sameTy depth t (.data image) do throw (.frame "refinement map")
  let some (init, a) := callable env.acts q.target q.init.name.text | throw (.name q.init.name.text)
  let t ← result env q.target a
  unless a.span == q.init.span && a.params.isEmpty && a.selfParam.isNone &&
      sameTy depth t (.data image) do throw (.frame "refinement init")
  let some (next, b) := callable env.acts q.target q.next.name.text | throw (.name q.next.name.text)
  let t ← result env q.target b
  unless b.span == q.next.span && b.params.isEmpty && b.selfParam.any (·.mode == .move) &&
      sameTy depth t (.data image) do throw (.frame "refinement next")
  return (map, init, next, image)

/-- What the functions of one request reach. -/
def rootsOf (map init next : Nat) : List (Bool × Nat) := [(false, map), (true, init), (true, next)]

/-- A request without fairness is judged if its functions compile. A signature that does not fit refuses
the model. -/
def place (env : Env) (defs : Defs) (owner : String) (q : Request) : Load (Obligation × Option Refined) :=
  if isFair q.pending.target then .ok (⟨q, .fair⟩, none) else
  match entryPoints env owner q with
  | .error w => .gap w
  | .ok (map, init, next, image) => match link env (rootsOf map init next) with
    | .ok p => .ok (⟨q, .selected⟩, some ⟨q.at_, { p with defs }, map, init, next, image⟩)
    | .error w => .ok (⟨q, .unsupported w⟩, none)

def placeAll (env : Env) (defs : Defs) (owner : String) :
    List Request → Load (List (Obligation × Option Refined))
  | [] => .ok []
  | q :: qs => match place env defs owner q with
    | .gap w => .gap w
    | .stop w => .stop w
    | .ok x => match placeAll env defs owner qs with
      | .gap w => .gap w
      | .stop w => .stop w
      | .ok xs => .ok (x :: xs)

/-- Every request in source order with its standing, and what a selected one runs. -/
def placed (g : Graph) (m : String) (route : Route) : Except Refusal (List (Obligation × Option Refined)) :=
  match requests g m with
  | .error e => .error (.admission e)
  | .ok qs => match route, qs with
    | .states, qs => .ok (qs.map fun q => (⟨q, .unasked⟩, none))
    | .finite, [] => .ok []
    | .finite, qs => match prepare g m with
      | .error e => .error (.admission e)
      | .ok (plan, _) => match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match placeAll env defs owner qs with
          | .gap w => .error (.gap w)
          | .stop w => .error (.stop w)
          | .ok xs => .ok xs

structure RefineContext where
  /-- What `readS` gives. It alone decides the states, the steps and every failure but those here. -/
  steps : StepContext
  /-- Every request in source order, with its standing. -/
  standings : List (Occurrence × Standing)
  /-- The selected ones, in the same order. -/
  refined : List Refined

/-- The entry point for a model whose requests are judged. -/
def readR (g : Graph) (m : String) (route : Route) : Except Refusal RefineContext :=
  match readS g m with
  | .error e => .error e
  | .ok s => match placed g m route with
    | .error e => .error e
    | .ok xs => .ok ⟨s, xs.map fun x => (x.1.request.at_, x.1.standing), xs.filterMap (·.2)⟩

/-! ## What a request owes -/

/-- All states that a run gives. A fault in any branch is a fault, whatever the others give. -/
def Run.whole : Run → Res (List V)
  | .gap g => .gap g
  | .done _ true => .fault
  | .done vs false => .ok vs

def Refined.imageOf (r : Refined) (v : V) : Res V := eval r.table budget [] (.call r.map [.lit v])

/-- Every start of the spec. -/
def Refined.starts (r : Refined) : Res (List V) := (run r.table budget [] (.call r.init [])).whole

/-- Every state that the spec steps to from `a`. There may be none. -/
def Refined.after (r : Refined) (a : V) : Res (List V) :=
  (run r.table budget [] (.call r.next [.lit a])).whole

/-- The image of a state, with every step of the spec from it. -/
def Refined.look (r : Refined) (v : V) : Res (V × List V) :=
  match r.imageOf v with
  | .fault => .fault
  | .gap g => .gap g
  | .ok a => match r.after a with
    | .fault => .fault
    | .gap g => .gap g
    | .ok ws => .ok (a, ws)

/-- Does the start `v` map to a start of the spec? -/
def Refined.opens (r : Refined) (v : V) : Res Bool :=
  match r.look v with
  | .fault => .fault
  | .gap g => .gap g
  | .ok (a, _) => match r.starts with
    | .fault => .fault
    | .gap g => .gap g
    | .ok vs => .ok (mem a vs)

/-- Does the step leave the image unchanged, or is it a step of the spec? Both ends are looked at first. -/
def Refined.moves (r : Refined) (e : Edge) : Res Bool :=
  match r.look e.source with
  | .fault => .fault
  | .gap g => .gap g
  | .ok (a, ws) => match r.look e.target with
    | .fault => .fault
    | .gap g => .gap g
    | .ok (b, _) => .ok (a.same b || mem b ws)

/-- The first request whose answer is no. A fault or a gap in any of them is no verdict. -/
def firstOpen (f : Refined → Res Bool) : List Refined → Res (Option Occurrence)
  | [] => .ok none
  | r :: rs => match firstOpen f rs with
    | .fault => .fault
    | .gap g => .gap g
    | .ok rest => match f r with
      | .fault => .fault
      | .gap g => .gap g
      | .ok true => .ok rest
      | .ok false => .ok (some r.at_)

/-- What the start `v` owes to the requests. -/
def RefineContext.opens (c : RefineContext) (v : V) : Res (Option Occurrence) :=
  firstOpen (·.opens v) c.refined

/-- What the step `e` owes to them. -/
def RefineContext.moves (c : RefineContext) (e : Edge) : Res (Option Occurrence) :=
  firstOpen (·.moves e) c.refined

/-- The model refines the spec of `r` through its map, but for the spec's fairness. -/
structure Refined.Holds (r : Refined) (s : StepContext) : Prop where
  /-- Every raw start, whatever the constraints say of it. -/
  starts : ∀ v ∈ s.context.base.starts, r.opens v = .ok true
  states : ∀ v, s.context.Within v → ∃ seen, r.look v = .ok seen
  /-- Every raw step. By `Refined.Holds.target` the map has a value at its target too. -/
  steps : ∀ e, s.Takes e → r.moves e = .ok true

/-- Safe as before, and every selected request holds. -/
def RefineContext.Safe (c : RefineContext) : Prop := c.steps.Safe ∧ ∀ r ∈ c.refined, r.Holds c.steps

/-! ## How a request fails -/

/-- Why a request fails, by its occurrence. These are no slots of `SourceSem.Failure` or
`StepFailure`. -/
inductive RefineFailure where
  /-- The start of the trace maps to no start of the spec. -/
  | start (at_ : Occurrence)
  /-- The last step of the trace changes the image, and is no step of the spec. -/
  | step (at_ : Occurrence)
  deriving DecidableEq

def RefineFailure.at_ : RefineFailure → Occurrence
  | .start k | .step k => k

/-- A start that maps to no start of the spec of `k`. The constraints may exclude it, so
`Context.passes` is not asked. They must answer, and no invariant fails there. -/
structure RefineContext.BadStart (c : RefineContext) (v : V) (k : Occurrence) : Prop where
  raw : v ∈ c.steps.context.base.starts
  answered : ∃ b, c.steps.context.lets none v = .ok b
  sound : c.steps.context.base.sound v = true
  fails : c.opens v = .ok (some k)

/-- Do the start and every step of a trace, last state first, satisfy the requests? -/
def RefineContext.quiet (c : RefineContext) : List V → Prop
  | [] => True
  | [v] => c.opens v = .ok none
  | w :: v :: rest => c.moves ⟨v, w⟩ = .ok none ∧ c.quiet (v :: rest)

/-- The step `e` is none that request `k` allows, after a trace that ends in its source. The trace is as in
`StepContext.Witness`, and no request fails on it either. The step satisfies the step properties, which
come first. -/
structure RefineContext.BadStep (c : RefineContext) (before : List V) (e : Edge) (k : Occurrence) :
    Prop where
  path : c.steps.context.base.path (e.source :: before)
  admitted : c.steps.context.passes (e.source :: before) = true
  clean : ∀ v ∈ e.source :: before, c.steps.context.base.diagnostic v = .ok none
  quiet : c.steps.quiet (e.source :: before)
  refines : c.quiet (e.source :: before)
  raw : e.target ∈ c.steps.context.base.edges e.source
  settled : c.steps.context.Settled e
  properties : c.steps.judge e = .ok none
  fails : c.moves e = .ok (some k)

/-- A trace, last state first, that shows how a request fails. -/
def RefineContext.Violation (c : RefineContext) (tr : List V) (f : RefineFailure) : Prop :=
  match tr, f with
  | [v], .start k => c.BadStart v k
  | w :: v :: before, .step k => c.BadStep before ⟨v, w⟩ k
  | _, _ => False

def BoundR (g : Graph) (m : String) (route : Route) (scope : Coverage) (c : RefineContext) : Prop :=
  readR g m route = .ok c ∧ c.steps.context.base.scope = scope

/-- `SafeS`, and every request that the route selects holds. The scope is that of `SafeS`, so it still
lists every request. `RefineStatementV11` says what a claim covers. -/
def SafeR (g : Graph) (m : String) (route : Route) (scope : Coverage) : Prop :=
  ∃ c, BoundR g m route scope c ∧ c.Safe

def ViolationR (g : Graph) (m : String) (route : Route) (scope : Coverage) (tr : List V)
    (f : RefineFailure) : Prop :=
  ∃ c, BoundR g m route scope c ∧ c.Violation tr f

/-! ## The requests are the pending ones -/

/-- Each request has the obligation of its place, the source text of its place, and that place. -/
theorem requestsFrom_ok {items r owner i} : ∀ {k ws xs qs},
    requestsFrom items r owner i k ws xs = .ok qs →
    xs.mapM (obligation items r.specs owner i) = .ok (qs.map (·.pending)) ∧ qs.map (·.written) = ws ∧
      qs.map (·.at_) = (List.range' k qs.length).map (⟨i, ·⟩)
  | _, [], [], _, h => by cases h; exact ⟨rfl, rfl, rfl⟩
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | k, w :: ws, x :: xs, qs, h => by
    simp only [requestsFrom, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i q one
    split at h <;> try contradiction
    rename_i rest more
    cases h
    obtain ⟨pending, written, places⟩ := requestsFrom_ok more
    simp only [request, Bind.bind, Except.bind, Pure.pure, Except.pure] at one
    split at one <;> try contradiction
    rename_i p owed
    have same : q.pending = p ∧ q.written = w ∧ q.at_ = ⟨i, k⟩ := by
      repeat' first | contradiction | (cases one; exact ⟨rfl, rfl, rfl⟩) | split at one
    obtain ⟨rfl, rfl, place⟩ := same
    refine ⟨?_, by rw [List.map_cons, written], ?_⟩
    · simp only [List.mapM_cons, owed, pending, Bind.bind, Except.bind, Pure.pure, Except.pure, List.map_cons]
    · simp only [List.map_cons, List.length_cons, List.range'_succ, place, places]

/-- What the plan of a model with entries `es` leaves pending. -/
def Pends (g : Graph) (m : String) (linked : Link.Linked) (items : List Item) (es : List ModelEntry)
    (pending : List Pending) : Prop :=
  refinesOf es = [] ∧ pending = [] ∨ ∃ rs i r owner, refinesOf es = [(rs, i)] ∧
    linked.result g m = .ok r ∧ endpoints items es = .ok owner ∧
    rs.mapM (obligation items r.specs owner i) = .ok pending

theorem planOf_pends {g linked flat m items es base rest p}
    (h : planOf g linked flat m items es base rest = .ok p) : Pends g m linked items es p.pending := by
  unfold planOf at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · rename_i none
    split at h <;> try contradiction
    cases h
    exact .inl ⟨none, rfl⟩
  · rename_i rs i one
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i r found
    split at h <;> try contradiction
    rename_i owner state
    split at h <;> try contradiction
    rename_i pending owed
    split at h <;> try contradiction
    cases h
    exact .inr ⟨rs, i, r, owner, one, found, state, owed⟩
  · cases h

theorem prior_pends {g m p} (h : Loading.prepare g m = .ok p) :
    ∃ linked flat items es, canonical g m = .ok (linked, flat, items, es) ∧
      Pends g m linked items es p.pending := by
  unfold Loading.prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i graph modules
  split at h <;> try contradiction
  rename_i flat models
  split at h <;> try contradiction
  rename_i path items unit
  split at h <;> try contradiction
  rename_i model chosen
  have read : canonical g m = .ok (.pinned graph, flat, items, model.entries) := by
    simp only [canonical, selectedGraph, Link.link_prior modules, Link.Linked.graph, models, unit, chosen, Bind.bind,
      Except.bind, Pure.pure, Except.pure]
  refine ⟨_, _, _, _, read, ?_⟩
  split at h
  · rename_i none
    split at h <;> try contradiction
    cases h
    exact .inl ⟨List.isEmpty_iff.mp none, rfl⟩
  · split at h <;> try contradiction
    rename_i rs i one
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i r found
    split at h <;> try contradiction
    rename_i owner state
    split at h <;> try contradiction
    rename_i pending owed
    split at h <;> try contradiction
    cases h
    exact .inr ⟨rs, i, r, owner, one, found, state, owed⟩

theorem prepare_pends {g m p fs} (h : prepare g m = .ok (p, fs)) :
    ∃ linked flat items es, canonical g m = .ok (linked, flat, items, es) ∧
      Pends g m linked items es p.pending := by
  unfold prepare at h
  split at h
  · rename_i q read
    cases h
    unfold admit at read
    split at read
    · rename_i prior
      cases read
      exact prior_pends prior
    · simp only [Bind.bind, Except.bind] at read
      split at read <;> try contradiction
      rename_i found
      exact ⟨_, _, _, _, found, planOf_pends read⟩
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i found
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i plan
    cases h
    exact ⟨_, _, _, _, found, planOf_pends plan⟩

/-- **The requests read again are the ones that the plan leaves pending**, all of them and in its order.
The places count from 0. -/
theorem requests_pending {g m p fs qs} (h : prepare g m = .ok (p, fs)) (r : requests g m = .ok qs) :
    qs.map (·.pending) = p.pending ∧ ∃ i, qs.map (·.at_) = (List.range qs.length).map (⟨i, ·⟩) := by
  obtain ⟨linked, flat, items, es, read, pends⟩ := prepare_pends h
  simp only [requests, read, Bind.bind, Except.bind, Pure.pure, Except.pure] at r
  rcases pends with ⟨none, pending⟩ | ⟨rs, i, u, owner, one, found, state, owed⟩
  · simp only [none] at r
    cases r
    exact ⟨pending.symm, 0, rfl⟩
  · simp only [one, found, state] at r
    split at r <;> try contradiction
    obtain ⟨pending, _, places⟩ := requestsFrom_ok r
    exact ⟨Except.ok.inj (pending.symm.trans owed), i, by rw [places, List.range_eq_range']⟩

/-- A place in the list is one request. Two that ask the same are still two. -/
theorem requests_distinct {g m p fs qs} (h : prepare g m = .ok (p, fs)) (r : requests g m = .ok qs) :
    (qs.map (·.at_)).Nodup := by
  obtain ⟨_, i, places⟩ := requests_pending h r
  rw [places]
  exact List.pairwise_map.mpr (List.nodup_range.imp fun e k => e (Occurrence.mk.inj k).2)

/-- The position is that of the setting in the plan. -/
theorem request_position {items r owner at_ w x q} (h : request items r owner at_ w x = .ok q) :
    q.at_ = at_ ∧ q.pending.position = at_.position := by
  simp only [request, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i p owed
  have place : p.position = at_.position := by
    simp only [obligation, Bind.bind, Except.bind, Pure.pure, Except.pure] at owed
    repeat' first | contradiction | (cases owed; rfl) | split at owed
  repeat' first | contradiction | (cases h; exact ⟨rfl, place⟩) | split at h

theorem requestsFrom_position {items r owner i} : ∀ {k ws xs qs},
    requestsFrom items r owner i k ws xs = .ok qs → ∀ q ∈ qs, q.pending.position = q.at_.position
  | _, [], [], _, h => by cases h; simp
  | _, [], _ :: _, _, h => by cases h
  | _, _ :: _, [], _, h => by cases h
  | k, w :: ws, x :: xs, qs, h => by
    simp only [requestsFrom, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i q one
    split at h <;> try contradiction
    rename_i rest more
    cases h
    intro j hj
    rcases List.mem_cons.mp hj with rfl | hj
    · obtain ⟨place, position⟩ := request_position one
      rw [place, position]
    · exact requestsFrom_position more j hj

theorem requests_position {g m qs} (r : requests g m = .ok qs) :
    ∀ q ∈ qs, q.pending.position = q.at_.position := by
  simp only [requests, Bind.bind, Except.bind, Pure.pure, Except.pure] at r
  split at r <;> try contradiction
  split at r
  · cases r; simp
  · split at r <;> try contradiction
    split at r <;> try contradiction
    split at r <;> try contradiction
    exact requestsFrom_position r
  · cases r

/-! ## Each judged request runs what the source names -/

/-- The environment of the requests is the one in which the loader reads the model. -/
theorem scene_reads {plan m env defs owner} (h : scene plan m = .ok (env, defs, owner)) :
    Reads plan m env owner ∧ defsOf env = .ok defs := by
  unfold scene at h
  obtain ⟨⟨path, all⟩, unit, h⟩ := Load.bind_ok h
  obtain ⟨model, chosen, h⟩ := Load.bind_ok h
  obtain ⟨⟨consts, env'⟩, read, h⟩ := Load.bind_ok h
  obtain ⟨defs', types, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  rename_i e s set
  split at h <;> try contradiction
  rename_i o n name
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  cases h
  exact ⟨⟨path, all, _, model, consts, e, s, o, n, ofRes_ok unit, rfl, ofRes_ok chosen, read, set, name, rfl⟩,
    Load.of_ok types⟩

/-- There is one such environment, and one state type. So it is that of the states, the constraints and the
step properties too (`attached`, `attachedS`). -/
theorem Reads.unique {plan m env env' owner owner'} (a : Reads plan m env owner)
    (b : Reads plan m env' owner') : env = env' ∧ owner = owner' := by
  obtain ⟨_, _, _, _, _, _, _, _, _, u, rfl, c, r, s, p, rfl⟩ := a
  obtain ⟨_, _, _, _, _, _, _, _, _, u', rfl, c', r', s', p', rfl⟩ := b
  cases u.symm.trans u'
  cases c.symm.trans c'
  cases r.symm.trans r'
  cases s.symm.trans s'
  cases p.symm.trans p'
  exact ⟨rfl, rfl⟩

/-- `r` runs the map and the two actions that `q` names, as declared in `env`, compiled into its table. -/
structure Refined.Runs (r : Refined) (env : Env) (owner : String) (q : Request) : Prop where
  place : r.at_ = q.at_
  unfair : isFair q.pending.target = false
  points : entryPoints env owner q = .ok (r.map, r.init, r.next, r.image)
  table : ∃ defs linked, defsOf env = .ok defs ∧ link env (rootsOf r.map r.init r.next) = .ok linked ∧
    r.table = { linked with defs }

/-- A request is judged exactly if it is selected, and then by what it names. -/
def Fits (plan : Plan) (m : String) (x : Obligation × Option Refined) : Prop :=
  match x.2 with
  | none => x.1.standing ≠ .selected
  | some r => x.1.standing = .selected ∧ ∃ env owner, Reads plan m env owner ∧ r.Runs env owner x.1.request

theorem place_fits {plan m env defs owner q x} (reads : Reads plan m env owner) (types : defsOf env = .ok defs)
    (h : place env defs owner q = .ok x) : x.1.request = q ∧ Fits plan m x := by
  unfold place at h
  split at h
  · cases h
    exact ⟨rfl, nofun⟩
  · rename_i fair
    split at h
    · cases h
    · rename_i points
      split at h
      · rename_i linked e
        cases h
        exact ⟨rfl, rfl, env, owner, reads, rfl, by simpa using fair, points, defs, linked, types, e, rfl⟩
      · cases h
        exact ⟨rfl, nofun⟩

theorem placeAll_fits {plan m env defs owner} (reads : Reads plan m env owner) (types : defsOf env = .ok defs) :
    ∀ {qs xs}, placeAll env defs owner qs = .ok xs →
      xs.map (·.1.request) = qs ∧ ∀ x ∈ xs, Fits plan m x
  | [], _, h => by cases h; exact ⟨rfl, by simp⟩
  | q :: qs, xs, h => by
    unfold placeAll at h
    split at h <;> try contradiction
    rename_i x one
    split at h <;> try contradiction
    rename_i rest more
    cases h
    obtain ⟨same, fits⟩ := place_fits reads types one
    obtain ⟨names, all⟩ := placeAll_fits reads types more
    refine ⟨by rw [List.map_cons, same, names], fun y hy => ?_⟩
    rcases List.mem_cons.mp hy with rfl | hy
    · exact fits
    · exact all y hy

theorem placed_fits {g m route plan fs xs} (p : prepare g m = .ok (plan, fs))
    (h : placed g m route = .ok xs) :
    requests g m = .ok (xs.map (·.1.request)) ∧ ∀ x ∈ xs, Fits plan m x := by
  unfold placed at h
  split at h <;> try contradiction
  rename_i qs read
  rw [read]
  split at h
  · cases h
    refine ⟨by simp [Function.comp_def], fun x hx => ?_⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp hx
    exact nofun
  · cases h
    exact ⟨rfl, by simp⟩
  · rw [p] at h
    dsimp only at h
    split at h <;> try contradiction
    rename_i env defs owner s
    obtain ⟨reads, types⟩ := scene_reads s
    split at h <;> try contradiction
    rename_i all
    cases h
    obtain ⟨names, fits⟩ := placeAll_fits reads types all
    exact ⟨by rw [names], fits⟩

/-- The occurrences that the standings select. -/
def RefineContext.selected (c : RefineContext) : List Occurrence :=
  (c.standings.filter (·.2 = .selected)).map (·.1)

theorem fits_selected {plan m} : ∀ {xs : List (Obligation × Option Refined)}, (∀ x ∈ xs, Fits plan m x) →
    (xs.filterMap (·.2)).map (·.at_) =
      ((xs.map fun x => (x.1.request.at_, x.1.standing)).filter (·.2 = .selected)).map (·.1)
  | [], _ => rfl
  | (o, none) :: xs, h => by
    have one : o.standing ≠ .selected := h _ List.mem_cons_self
    have more := fits_selected fun x hx => h x (List.mem_cons_of_mem _ hx)
    simp [one, more]
  | (o, some r) :: xs, h => by
    have one : Fits plan m (o, some r) := h _ List.mem_cons_self
    obtain ⟨yes, _, _, _, runs⟩ := one
    have more := fits_selected fun x hx => h x (List.mem_cons_of_mem _ hx)
    dsimp only at yes runs
    simp [yes, more, runs.place]

theorem readR_parts {g m route c} (h : readR g m route = .ok c) : readS g m = .ok c.steps ∧
    ∃ xs, placed g m route = .ok xs ∧ c.standings = xs.map (fun x => (x.1.request.at_, x.1.standing)) ∧
      c.refined = xs.filterMap (·.2) := by
  unfold readR at h
  split at h <;> try contradiction
  rename_i s read
  split at h <;> try contradiction
  rename_i xs all
  cases h
  exact ⟨read, xs, all, rfl, rfl⟩

/-- **Every request of the source has one standing, in its order, and the judged ones are the selected
ones.** Each runs the map and the actions that its request names, from the environment of the model. -/
theorem attachedR {g m route plan fs c} (p : prepare g m = .ok (plan, fs)) (r : readR g m route = .ok c) :
    ∃ qs, requests g m = .ok qs ∧ qs.map (·.pending) = plan.pending ∧
      c.standings.map (·.1) = qs.map (·.at_) ∧ c.refined.map (·.at_) = c.selected ∧
      ∀ k ∈ c.refined, ∃ q ∈ qs, ∃ env owner, Reads plan m env owner ∧ k.Runs env owner q := by
  obtain ⟨_, xs, all, standings, refined⟩ := readR_parts r
  obtain ⟨read, fits⟩ := placed_fits p all
  refine ⟨_, read, (requests_pending p read).1, by simp [standings, Function.comp_def], ?_, fun k hk => ?_⟩
  · rw [refined, fits_selected fits, RefineContext.selected, standings]
  · rw [refined] at hk
    obtain ⟨⟨o, _⟩, hx, rfl⟩ := List.mem_filterMap.mp hk
    obtain ⟨_, env, owner, reads, runs⟩ := fits _ hx
    exact ⟨o.request, List.mem_map.mpr ⟨_, hx, rfl⟩, env, owner, reads, runs⟩

/-! ## What the answers mean -/

theorem Refined.look_ok {r : Refined} {v a ws} :
    r.look v = .ok (a, ws) ↔ r.imageOf v = .ok a ∧ r.after a = .ok ws := by
  unfold Refined.look
  constructor
  · intro h
    split at h <;> try contradiction
    rename_i b image
    split at h <;> try contradiction
    rename_i us after
    cases h
    exact ⟨image, after⟩
  · rintro ⟨image, after⟩
    simp only [image, after]

theorem Refined.opens_ok {r : Refined} {v b} (h : r.opens v = .ok b) :
    ∃ a ws vs, r.look v = .ok (a, ws) ∧ r.starts = .ok vs ∧ b = mem a vs := by
  unfold Refined.opens at h
  split at h <;> try contradiction
  rename_i a ws look
  split at h <;> try contradiction
  rename_i vs starts
  cases h
  exact ⟨a, ws, vs, look, starts, rfl⟩

theorem Refined.moves_ok {r : Refined} {e b} (h : r.moves e = .ok b) :
    ∃ a ws a' us, r.look e.source = .ok (a, ws) ∧ r.look e.target = .ok (a', us) ∧
      b = (a.same a' || mem a' ws) := by
  unfold Refined.moves at h
  split at h <;> try contradiction
  rename_i a ws source
  split at h <;> try contradiction
  rename_i a' us target
  cases h
  exact ⟨a, ws, a', us, source, target, rfl⟩

theorem firstOpen_none {f : Refined → Res Bool} : ∀ {rs}, firstOpen f rs = .ok none ↔ ∀ r ∈ rs, f r = .ok true
  | [] => by simp [firstOpen]
  | r :: rs => by
    constructor
    · intro h
      unfold firstOpen at h
      split at h <;> try contradiction
      rename_i rest e
      split at h <;> try contradiction
      · rename_i yes
        cases h
        exact List.forall_mem_cons.mpr ⟨yes, firstOpen_none.mp e⟩
      · cases h
    · intro h
      obtain ⟨yes, all⟩ := List.forall_mem_cons.mp h
      simp only [firstOpen, firstOpen_none.mpr all, yes]

/-- The occurrence that a scan gives is that of the first request which says no. Every other request has an
answer too. -/
theorem firstOpen_some {f : Refined → Res Bool} {k} : ∀ {rs}, firstOpen f rs = .ok (some k) →
    ∃ before r after, rs = before ++ r :: after ∧ r.at_ = k ∧ f r = .ok false ∧
      (∀ j ∈ before, f j = .ok true) ∧ ∀ j ∈ after, ∃ b, f j = .ok b
  | [], h => by cases h
  | r :: rs, h => by
    unfold firstOpen at h
    split at h <;> try contradiction
    rename_i rest e
    split at h <;> try contradiction
    · rename_i yes
      cases h
      obtain ⟨before, j, after, rfl, place, no, first, others⟩ := firstOpen_some e
      exact ⟨r :: before, j, after, rfl, place, no, List.forall_mem_cons.mpr ⟨yes, first⟩, others⟩
    · rename_i no
      cases h
      refine ⟨[], r, rs, rfl, rfl, no, by simp, ?_⟩
      cases rest with
      | none => exact fun j hj => ⟨true, firstOpen_none.mp e j hj⟩
      | some k' =>
        obtain ⟨before, i, after, rfl, _, no', first, others⟩ := firstOpen_some e
        intro j hj
        rcases List.mem_append.mp hj with hj | hj
        · exact ⟨true, first j hj⟩
        · rcases List.mem_cons.mp hj with rfl | hj
          · exact ⟨false, no'⟩
          · exact others j hj

/-- The map has a value at the target of every step, and the spec runs from it without a fault. -/
theorem Refined.Holds.target {r : Refined} {s : StepContext} (h : r.Holds s) {e} (t : s.Takes e) :
    ∃ seen, r.look e.target = .ok seen := by
  obtain ⟨_, _, a', us, _, target, _⟩ := Refined.moves_ok (h.steps e t)
  exact ⟨(a', us), target⟩

/-- The states of the spec, reached from its starts by its steps. -/
inductive Refined.Reaches (r : Refined) : V → Prop where
  | start : r.starts = .ok vs → a ∈ vs → r.Reaches a
  | step : r.Reaches a → r.after a = .ok ws → b ∈ ws → r.Reaches b

/-- What a request that holds says: every state within the constraints maps to a state of the spec. -/
theorem Refined.Holds.image {r : Refined} {s : StepContext} (h : r.Holds s) {v} (inside : s.context.Within v) :
    ∃ a, r.imageOf v = .ok a ∧ r.Reaches a := by
  induction inside with
  | @start v raw _ =>
    obtain ⟨a, ws, vs, look, starts, yes⟩ := Refined.opens_ok (h.starts v raw)
    exact ⟨a, (Refined.look_ok.mp look).1, .start starts (mem_iff.mp yes.symm)⟩
  | @step v w inside raw _ ih =>
    obtain ⟨b, image, reached⟩ := ih
    obtain ⟨a, ws, a', us, source, target, yes⟩ := Refined.moves_ok (h.steps ⟨v, w⟩ ⟨inside, raw⟩)
    obtain ⟨from_, after⟩ := Refined.look_ok.mp source
    cases image.symm.trans from_
    refine ⟨a', (Refined.look_ok.mp target).1, ?_⟩
    rcases Bool.or_eq_true _ _ |>.mp yes.symm with same | mem
    · exact same_iff.mp same ▸ reached
    · exact .step reached after (mem_iff.mp mem)

/-! ## Never both -/

theorem readR_steps {g m route c} (h : readR g m route = .ok c) : readS g m = .ok c.steps :=
  (readR_parts h).1

theorem boundS_of_boundR {g m route scope c} (h : BoundR g m route scope c) : BoundS g m scope c.steps :=
  ⟨readR_steps h.1, h.2⟩

/-- Judging the requests never makes a model safe that was not. -/
theorem safeS_of_safeR {g m route scope} : SafeR g m route scope → SafeS g m scope
  | ⟨c, b, safe⟩ => ⟨c.steps, boundS_of_boundR b, safe.1⟩

/-- A proof of `SafeS` is the first half of `SafeR`, as it stands. -/
theorem safeR_of_safeS {g m route scope c} (bound : BoundR g m route scope c) (steps : SafeS g m scope)
    (holds : ∀ r ∈ c.refined, r.Holds c.steps) : SafeR g m route scope := by
  obtain ⟨s, b, safe⟩ := steps
  cases Except.ok.inj (b.1.symm.trans (readR_steps bound.1))
  exact ⟨c, bound, safe, holds⟩

theorem safeR_iff {g m route scope c} (h : BoundR g m route scope c) : SafeR g m route scope ↔ c.Safe := by
  constructor
  · rintro ⟨d, hd, s⟩
    cases Except.ok.inj (hd.1.symm.trans h.1)
    exact s
  · exact fun s => ⟨c, h, s⟩

theorem RefineContext.BadStep.takes {c : RefineContext} {before e k} (w : c.BadStep before e k) :
    c.steps.Takes e := ⟨path_within w.path w.admitted, w.raw⟩

/-- A start that does not map to a start of the spec rules out safety, whatever the reason and whatever the
constraints say of it. -/
theorem RefineContext.owed_start {c : RefineContext} {v} (raw : v ∈ c.steps.context.base.starts)
    (bad : c.opens v ≠ .ok none) : ¬ c.Safe :=
  fun safe => bad (firstOpen_none.mpr fun r hr => (safe.2 r hr).starts v raw)

/-- So does a step that is judged and is none of the spec, also one to an excluded state or to one that
another step reaches. -/
theorem RefineContext.owed_step {c : RefineContext} {e} (takes : c.steps.Takes e)
    (bad : c.moves e ≠ .ok none) : ¬ c.Safe :=
  fun safe => bad (firstOpen_none.mpr fun r hr => (safe.2 r hr).steps e takes)

theorem RefineContext.exclusive {c : RefineContext} {tr f} (safe : c.Safe) : ¬ c.Violation tr f := by
  unfold RefineContext.Violation
  split
  · exact fun w => RefineContext.owed_start w.raw (by rw [w.fails]; nofun) safe
  · exact fun w => RefineContext.owed_step w.takes (by rw [w.fails]; nofun) safe
  · exact id

/-- No model is safe and has a request that fails, by the same route. -/
theorem exclusiveR {g m route scope scope' tr f} (safe : SafeR g m route scope) :
    ¬ ViolationR g m route scope' tr f := by
  rintro ⟨d, hd, bad⟩
  obtain ⟨c, hc, safe⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  exact RefineContext.exclusive safe bad

/-- Nor is it safe and has a failing step or a failing state. -/
theorem exclusiveR_step {g m route scope scope' tr f} (safe : SafeR g m route scope) :
    ¬ ViolationS g m scope' tr f := exclusiveS (safeS_of_safeR safe)

theorem exclusiveR_state {g m route scope scope' tr f} (safe : SafeR g m route scope) :
    ¬ ViolationC g m scope' tr f := exclusiveS_state (safeS_of_safeR safe)

/-- A failure names a request that the route selects, and it is that of the first which says no. -/
theorem RefineContext.Violation.first {c : RefineContext} {tr f} (h : c.Violation tr f) :
    ∃ before r after, c.refined = before ++ r :: after ∧ r.at_ = f.at_ := by
  unfold RefineContext.Violation at h
  split at h
  · obtain ⟨before, r, after, e, place, _⟩ := firstOpen_some h.fails
    exact ⟨before, r, after, e, place⟩
  · obtain ⟨before, r, after, e, place, _⟩ := firstOpen_some h.fails
    exact ⟨before, r, after, e, place⟩
  · exact h.elim

/-- A failing step has one failure: that of the first request which says no. No other occurrence and no other
kind fits the same trace. -/
theorem RefineContext.Violation.named {c : RefineContext} {w v before f k}
    (no : c.moves ⟨v, w⟩ = .ok (some k)) (h : c.Violation (w :: v :: before) f) : f = .step k := by
  unfold RefineContext.Violation at h
  split at h
  · rename_i e
    cases e
  · rename_i e
    cases e
    cases no.symm.trans h.fails
    rfl
  · exact h.elim

/-- So does a failing start. -/
theorem RefineContext.Violation.named_start {c : RefineContext} {v f k}
    (no : c.opens v = .ok (some k)) (h : c.Violation [v] f) : f = .start k := by
  unfold RefineContext.Violation at h
  split at h
  · rename_i e
    cases e
    cases no.symm.trans h.fails
    rfl
  · rename_i e
    cases e
  · exact h.elim

/-- A step on which some request faults or meets a gap is no counterexample, whatever the others say. -/
theorem RefineContext.unanswered {c : RefineContext} {w v before f}
    (none : ∀ k, c.moves ⟨v, w⟩ ≠ .ok (some k)) : ¬ c.Violation (w :: v :: before) f := by
  unfold RefineContext.Violation
  split
  · rename_i e
    cases e
  · rename_i e
    cases e
    exact fun h => none _ h.fails
  · exact id

/-- Nor is such a start. -/
theorem RefineContext.unanswered_start {c : RefineContext} {v f}
    (none : ∀ k, c.opens v ≠ .ok (some k)) : ¬ c.Violation [v] f := by
  unfold RefineContext.Violation
  split
  · rename_i e
    cases e
    exact fun h => none _ h.fails
  · rename_i e
    cases e
  · exact id

/-- An invariant that fails at the last state comes first. -/
theorem RefineContext.invariant_first {c : RefineContext} {w rest f}
    (bad : c.steps.context.base.sound w = false) : ¬ c.Violation (w :: rest) f := by
  unfold RefineContext.Violation
  split
  · rename_i e
    cases e
    intro k
    have := k.sound
    rw [bad] at this
    cases this
  · rename_i e
    cases e
    intro k
    have := k.settled.sound
    rw [bad] at this
    cases this
  · exact id

/-- So does a step property. -/
theorem RefineContext.property_first {c : RefineContext} {w v before f}
    (bad : c.steps.judge ⟨v, w⟩ ≠ .ok none) : ¬ c.Violation (w :: v :: before) f := by
  unfold RefineContext.Violation
  split
  · rename_i e
    cases e
  · rename_i e
    cases e
    exact fun k => bad k.properties
  · exact id

/-! ## Without requests -/

/-- The model asks for no refinement. -/
def RefineFree (g : Graph) (m : String) : Prop := requests g m = .ok []

/-- Such a model is read as before, by either route. -/
theorem readR_free {g m s} (free : RefineFree g m) (h : readS g m = .ok s) (route) :
    readR g m route = .ok ⟨s, [], []⟩ := by
  cases route <;> simp [readR, h, placed, show requests g m = .ok [] from free]

/-- The route of the states reads every request and judges none. -/
theorem readR_states {g m c} (h : readR g m .states = .ok c) : c.refined = [] := by
  obtain ⟨_, xs, all, _, refined⟩ := readR_parts h
  unfold placed at all
  split at all <;> try contradiction
  cases all
  rw [refined, List.filterMap_map]
  exact List.filterMap_eq_nil_iff.mpr fun _ _ => rfl

theorem RefineContext.safe_nil {c : RefineContext} (h : c.refined = []) : c.Safe ↔ c.steps.Safe :=
  ⟨(·.1), fun k => ⟨k, by simp [h]⟩⟩

theorem RefineContext.violation_nil {c : RefineContext} (h : c.refined = []) {tr f} :
    ¬ c.Violation tr f := by
  intro bad
  obtain ⟨_, _, _, e, _⟩ := bad.first
  simp [h] at e

/-- **Preservation.** Without requests, `SafeR` is `SafeS` and no request fails. -/
theorem safeR_free {g m scope route} (free : RefineFree g m) :
    SafeR g m route scope ↔ SafeS g m scope := by
  refine ⟨safeS_of_safeR, ?_⟩
  rintro ⟨s, b, safe⟩
  exact ⟨_, ⟨readR_free free b.1 route, b.2⟩, (RefineContext.safe_nil rfl).mpr safe⟩

theorem violationR_free {g m scope route tr f} (free : RefineFree g m) :
    ¬ ViolationR g m route scope tr f := by
  rintro ⟨c, b, bad⟩
  have same := Except.ok.inj (b.1.symm.trans (readR_free free (readR_steps b.1) route))
  exact RefineContext.violation_nil (congrArg RefineContext.refined same) bad

/-- The route of the states says what `SafeS` says, of a model whose requests can be read. -/
theorem safeR_states {g m scope qs} (read : requests g m = .ok qs) :
    SafeR g m .states scope ↔ SafeS g m scope := by
  refine ⟨safeS_of_safeR, ?_⟩
  rintro ⟨s, b, safe⟩
  have bound : readR g m .states = .ok ⟨s, qs.map (fun q => (q.at_, .unasked)), []⟩ := by
    simp only [readR, b.1, placed, read, List.map_map, List.filterMap_map, Function.comp_def]
    simp
  exact ⟨_, ⟨bound, b.2⟩, (RefineContext.safe_nil rfl).mpr safe⟩

theorem violationR_states {g m scope tr f} : ¬ ViolationR g m .states scope tr f := by
  rintro ⟨c, b, bad⟩
  exact RefineContext.violation_nil (readR_states b.1) bad

/-! ## Something is judged -/

theorem compact_some {vs : List V} (h : vs ≠ []) : compact vs ≠ [] := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ h
  unfold compact
  split
  · exact h
  · exact List.ne_nil_of_mem (mem_dedup.mpr hv)

theorem loadWith_starts {plan m extra p is} (h : loadWith plan m extra = .ok (p, is)) : p.starts ≠ [] := by
  unfold loadWith at h
  simp only [Bind.bind, Pure.pure] at h
  repeat' first
    | contradiction
    | (cases h; exact compact_some (by assumption))
    | split at h

theorem readC_starts {g m c} (h : readC g m = .ok c) : c.base.starts ≠ [] := by
  unfold readC at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i loaded
  split at h <;> try contradiction
  cases h
  exact loadWith_starts loaded

/-- A safe model has a state within the constraints, so a request that holds is not empty. By
`Refined.Holds.image` that state maps to one of the spec. -/
theorem RefineContext.inhabited {g m route scope c} (bound : BoundR g m route scope c) (safe : c.Safe) :
    ∃ v ∈ c.steps.context.base.starts, c.steps.context.Within v := by
  have read := readS_context (readR_steps bound.1)
  by_cases k : c.steps.context.constraints = []
  · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (readC_starts read)
    exact ⟨v, hv, .start hv (by simp [Context.lets_none, Context.filters, k, Program.admits, Program.meets])⟩
  · obtain ⟨v, hv, ok⟩ := ((Context.filtered k).mp safe.1.1).1
    exact ⟨v, hv, .start hv ok⟩

end F0.V11
