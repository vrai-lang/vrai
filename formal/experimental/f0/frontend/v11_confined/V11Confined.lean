import V11Behavior

/-!
# Temporal properties of models with constraints

`V11Temporal` leaves every property of a model with constraints open, since a constraint cuts the search and not the
model. Here such a property is judged as the Rust engine does (`properties.rs`, `search.rs`, `live.rs`), by what it asks. It is
split at `&&`, and each part is about one of these:

- **the first state**: a formula without a temporal operator. Every start owes it, also one that a constraint excludes;
- **every state**: `always(p)` for a `p` about one state. Every start owes it, every state within the constraints, and every
  raw successor of one, also an excluded one;
- **every step**: `always(p)` for a `p` that has a predicate of a step. Every raw step from a state within the constraints that
  changes the state owes it, also one that leaves the constraints. A predicate of one state is asked about its source;
- **the behavior as a whole**: every other formula, also one with an `always(p)` inside. It is about the behaviors that start
  in an admitted start and take admitted steps, or stutter. No excluded state is on one.

Fairness is that of `V11Behavior`, with its binders. An action is enabled where it gives another state, also one that the
constraints exclude, and it is taken by a step of the behavior, so by an admitted one. So a model whose only fair action
leads out of the constraints has no fair behavior from there. That a property holds asks for a fair behavior from every state
within the constraints, whatever the property is about, and for an admitted start. A failure stands without either.

What stays open, and says so: a property of a model without constraints (the older files judge it), a symmetry, a clause of the
fairness with a view (`changes:`) or without an instance, a predicate of a step anywhere but in an `always` of the third kind,
the past and branching time. Finite property binders use the same expansion as `V11Behavior` for predicates of one
state. Binders around predicates of a step stay open.

This file is a part of the statement. What checks a certificate is in `V11ConfinedCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Formulas with predicates of a step -/

/-- A predicate by its place among the functions, and what it is about. -/
inductive AtomQ where
  | state (i : Nat)
  /-- It takes the source of a step and its target. -/
  | step (i : Nat)
  deriving DecidableEq, Repr

def AtomQ.fn : AtomQ → Nat
  | .state i | .step i => i

/-- Does a function take two states and nothing else? -/
def takesStep (env : Env) (state : Nat) (owner : String) (f : FnItem) : M Bool := do
  match ← parameters (scopeOf env ⟨owner, f⟩) ⟨owner, f⟩ with
  | [(_, t), (_, u)] => pure (sameTy depth t (.data state) && sameTy depth u (.data state))
  | _ => pure false

/-- A predicate of a state or a step that a path names. -/
def atomAt (env : Env) (state : Nat) (p : Path) (s : Span) : M AtomQ := do
  let some (o, name) := pathTo p | no "predicate path" s
  let some (i, f) := callable env.funcs o name | throw (.name name)
  unless f.typeParams.isEmpty do no "predicate of a state or a step" s
  let one ← takesState env state o f
  let two ← takesStep env state o f
  unless one || two do no "predicate of a state or a step" s
  match ← result env o f with
  | .bool => pure (if two then .step i else .state i)
  | _ => no "predicate of a state or a step" s

/-- `inlined` for a predicate of a step. -/
def inlinedStep (env : Env) (state : Nat) (owner : String) (x y : Ident) (t u ret : Option TypeExpr) (body : Expr)
    (s : Span) : M Callable := do
  let some (name, _) := nth env.decls state | throw (.frame "state type")
  let plainly := fun (n : String) => TypeExpr.mk (.path ⟨[⟨n, s⟩], s⟩ []) s
  let t := t.getD (plainly name)
  let u := u.getD (plainly name)
  unless sameTy depth (← typeOf { env with owner } depth t) (.data state) &&
    sameTy depth (← typeOf { env with owner } depth u) (.data state) do no "predicate of a step" s
  if let some r := ret then
    unless sameTy depth (← typeOf { env with owner } depth r) .bool do no "predicate of a step" s
  pure ⟨owner, {
    isSpec := false, kind := .fn, name := ⟨"inline predicate", s⟩, selfParam := none, params := [.mk x t s, .mk y u s]
    ret := plainly "Bool", body := .mk [] body s, span := s }⟩

/-- `formula` with predicates of a step. -/
def phrase (env : Env) (state : Nat) : Nat → Nat → String → List Callable → Expr → M (Form AtomQ × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, owner, extra, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    let one := fun (f : Form AtomQ → Form AtomQ) (e : Expr) => do
      let (p, extra) ← phrase env state n d owner extra e
      pure (f p, extra)
    let two := fun (f : Form AtomQ → Form AtomQ → Form AtomQ) (a b : Expr) => do
      let (p, extra) ← phrase env state n d owner extra a
      let (q, extra) ← phrase env state n d owner extra b
      pure (f p q, extra)
    let state_ := fun (x : Ident) (t ret : Option TypeExpr) (body : Expr) => do
      let f ← inlined env state owner x t ret body s
      pure (Form.atom (.state (env.funcs.length + extra.length)), extra ++ [f])
    let step := fun (x y : Ident) (t u ret : Option TypeExpr) (body : Expr) => do
      let f ← inlinedStep env state owner x y t u ret body s
      pure (Form.atom (.step (env.funcs.length + extra.length)), extra ++ [f])
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => phrase env state n (d + 1) o extra e
      | none => do pure (.atom (← atomAt env state p s), extra)
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es with
      | [f], [e] =>
        if f.text == "always" then one .always e else
        if f.text == "eventually" then one .eventually e else no "temporal operator" s
      | [f], [a, b] => if f.text == "leads_to" then two .leadsTo a b else no "temporal operator" s
      | fs, [] =>
        if fs.any (otherOperators.contains ·.text) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => phrase env state n (d + 1) o extra e
        | none => no "temporal formula" s
      | _, _ => no "temporal operator" s
    | .unary .not e => one .not e
    | .binary .and a b => two .and a b
    | .binary .or a b => two .or a b
    | .binary .implies a b => two .implies a b
    | .block (.mk [] e _) => one id e
    | .closure [.mk x t _] body => state_ x (some t) none body
    | .closure [.mk x t _, .mk y u _] body => step x y (some t) (some u) none body
    | .lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body => state_ x t ret body
    | .lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _, .mk (.mk (.path ⟨[y], _⟩) _) u _] ret body => step x y t u ret body
    | _ => no "temporal formula" s

/-- One entry of `properties`, as `property` reads it. -/
def phraseOf (env : Env) (state : Nat) : Expr → M (Form AtomQ × List Callable)
  | .mk (.path p) s => match formulaAt env "Temporal" p with
    | some (o, e) => phrase env state elabFuel 0 o [] e
    | none => no "a function to Temporal" s
  | e => phrase env state elabFuel 0 "" [] e

/-! ## What a part of a property is about -/

/-- The formula, if it has no predicate of a step. -/
def Form.only : Form AtomQ → Option (Form Nat)
  | .atom (.state i) => some (.atom i)
  | .atom (.step _) => none
  | .not p => p.only.map .not
  | .and p q => p.only.bind fun a => q.only.map (.and a)
  | .or p q => p.only.bind fun a => q.only.map (.or a)
  | .implies p q => p.only.bind fun a => q.only.map (.implies a)
  | .always p => p.only.map .always
  | .eventually p => p.only.map .eventually
  | .leadsTo p q => p.only.bind fun a => q.only.map (.leadsTo a)

/-- One part of a property. The formula of the first three has no temporal operator. -/
inductive Duty where
  | initial (p : Form Nat)
  | invariant (p : Form Nat)
  | step (p : Form AtomQ)
  | live (p : Form Nat)
  deriving DecidableEq, Repr

/-- What a duty is about, for a report. -/
inductive Matter where
  | initial | invariant | step | live
  deriving DecidableEq, Repr

def Duty.matter : Duty → Matter
  | .initial _ => .initial
  | .invariant _ => .invariant
  | .step _ => .step
  | .live _ => .live

/-- A part by its kind. A predicate of a step in any other place gives none: the engine judges it on the graph, and this
file does not. -/
def Form.duty : Form AtomQ → Option Duty
  | .always p =>
    if p.still then some (match p.only with | some q => .invariant q | none => .step p) else
      (Form.always p).only.map .live
  | p => p.only.map fun q => if p.still then .initial q else .live q

def dutiesOf : List (Form AtomQ) → Option (List Duty)
  | [] => some []
  | p :: ps => p.duty.bind fun d => (dutiesOf ps).map (d :: ·)

/-- A judged property, with its predicates on a table of its own as for `JudgedT`. -/
structure JudgedQ where
  at_ : Occurrence
  table : Prog
  form : Form AtomQ
  duties : List Duty

def judgedOfQ (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedQ := do
  match phraseOf env state q.written with
  | .error w =>
    let some (t, p) := boundFormula env defs state q.written | throw w
    let f := p.mapAtoms AtomQ.state
    let some ds := dutiesOf f.conjuncts | throw w
    pure ⟨q.at_, t, f, ds⟩
  | .ok (f, extra) =>
    let some ds := dutiesOf f.conjuncts | throw (.frame "a predicate of a step outside of always")
    let t ← link { env with funcs := env.funcs ++ extra } (f.atoms.map (false, ·.fn))
    pure ⟨q.at_, { t with defs }, f, ds⟩

/-! ## Which properties are judged -/

/-- What becomes of a property here. Every other answer than `selected` leaves it to the older statements. -/
inductive AskedQ where
  | selected (parts : List Matter)
  /-- The model has no constraint, so nothing here is about it. -/
  | free
  /-- The model states a symmetry. -/
  | reduced
  /-- There is no meaning here for the fairness of the model. -/
  | unfair (why : Gap)
  /-- These clauses of the fairness watch a view. -/
  | viewed (ks : List Occurrence)
  /-- These have no instance. -/
  | vacant (ks : List Occurrence)
  /-- There is no meaning here for the property itself. -/
  | unsupported (why : Gap)
  deriving DecidableEq

def AskedQ.judged : AskedQ → Bool
  | .selected _ => true
  | _ => false

structure AnswerQ where
  query : Query
  asked : AskedQ
  judged : Option JudgedQ

def AnswerQ.brief (a : AnswerQ) : Occurrence × AskedQ := (a.query.at_, a.asked)

def answerQ (env : Env) (defs : Defs) (state : Nat) (q : Query) : AnswerQ :=
  match judgedOfQ env defs state q with
  | .ok j => ⟨q, .selected (j.duties.map (·.matter)), some j⟩
  | .error w => ⟨q, .unsupported w, .none⟩

/-- Every property with what becomes of it, and the fairness of the model if any of them is judged. -/
def confined (g : Graph) (m : String) : Except Refusal (Reading × List AnswerQ) :=
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (plan, fs) => match queries plan, leftOut plan "fairness", leftOut plan "symmetry" with
    | .error e, _, _ | _, .error e, _ | _, _, .error e => .error (.admission e)
    | .ok qs, .ok fair, .ok symmetry =>
      let shut := fun (w : AskedQ) => .ok (.none, qs.map (⟨·, w, .none⟩))
      if fs.isEmpty then shut .free else
      if symmetry.isSome then shut .reduced else
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | .none => .error (.gap (.name owner))
        | some state => match readingOf env defs state fair with
          | .error w => shut (.unfair w)
          | .ok x =>
            if !x.views.isEmpty then shut (.viewed x.views) else
            if !x.expansion.vacant.isEmpty then shut (.vacant x.expansion.vacant) else
            .ok (x, qs.map (answerQ env defs state))

structure ConfinedContext where
  /-- What `readR` gives by the finite route. It alone decides the states, the steps and the refinements. -/
  refined : RefineContext
  model : Reading
  /-- Every property in source order, with what becomes of it. -/
  standings : List (Occurrence × AskedQ)
  /-- The judged ones, in the same order. -/
  judged : List JudgedQ

/-- The entry point for a model with constraints whose properties are judged. -/
def readQ (g : Graph) (m : String) : Except Refusal ConfinedContext :=
  match readR g m .finite with
  | .error e => .error e
  | .ok c => match confined g m with
    | .error e => .error e
    | .ok (x, as) => .ok ⟨c, x, as.map (·.brief), as.filterMap (·.judged)⟩

abbrev ConfinedContext.context (c : ConfinedContext) : Context := c.refined.steps.context
abbrev ConfinedContext.base (c : ConfinedContext) : Program := c.context.base
def ConfinedContext.fairness (c : ConfinedContext) : Fairness := c.model.expansion.fairness

/-! ## Behaviors within the constraints -/

/-- A step of a behavior: one of `next` that the constraints let through, or none at all. -/
def Context.Moves (c : Context) (v w : V) : Prop := w = v ∨ w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true

def Context.Runs (c : Context) (σ : Nat → V) : Prop := ∀ n, c.Moves (σ n) (σ (n + 1))

/-- A run from a start that the constraints admit. -/
structure Context.Behaves (c : Context) (σ : Nat → V) : Prop where
  raw : σ 0 ∈ c.base.starts
  admitted : c.lets none (σ 0) = .ok true
  runs : c.Runs σ

/-- A fair behavior goes on from `v` within the constraints. `Fairness.Disabled` is about every result of the action, whatever the
constraints say of it, and `Fairness.Takes` about a step of this run. -/
def ConfinedContext.Continues (c : ConfinedContext) (v : V) : Prop :=
  ∃ σ, σ 0 = v ∧ c.context.Runs σ ∧ c.fairness.Fair σ

/-! ## Formulas about one moment -/

/-- The value of a formula without temporal operators. The others have none, and no duty but a live one has such a formula. -/
def Form.value {α} (A : α → Bool) : Form α → Bool
  | .atom a => A a
  | .not p => !p.value A
  | .and p q => p.value A && q.value A
  | .or p q => p.value A || q.value A
  | .implies p q => !p.value A || q.value A
  | .always _ | .eventually _ | .leadsTo _ _ => false

/-- Every predicate has an answer. -/
def settled {α} (T : α → Res Bool) : List α → Res Unit
  | [] => .ok ()
  | a :: as => match T a with
    | .ok _ => settled T as
    | .fault => .fault
    | .gap g => .gap g

/-- The value of the formula, once every predicate in it has an answer. -/
def Form.ask {α} (T : α → Res Bool) (f : Form α) : Res Bool :=
  match settled T f.atoms with
  | .ok _ => .ok (f.value fun a => match T a with | .ok b => b | _ => false)
  | .fault => .fault
  | .gap g => .gap g

/-- The property with `p` for its formula, which has the same predicates. -/
def JudgedQ.about (j : JudgedQ) (p : Form Nat) : JudgedT := ⟨j.at_, j.table, p⟩

/-- A predicate on a step. One of a state is about the source. -/
def JudgedQ.pair (j : JudgedQ) (e : Edge) : AtomQ → Res Bool
  | .state i => (j.about (.atom i)).truth i e.source
  | .step i => match eval j.table budget [] (.call i [.lit e.source, .lit e.target]) with
    | .ok (.bool b) => .ok b
    | .ok _ => .gap (.frame "predicate value")
    | .fault => .fault
    | .gap g => .gap g

def JudgedQ.now (j : JudgedQ) (p : Form Nat) (v : V) : Res Bool := p.ask ((j.about p).truth · v)
def JudgedQ.over (j : JudgedQ) (p : Form AtomQ) (e : Edge) : Res Bool := p.ask (j.pair e)

/-! ## What a property owes -/

/-- What one part asks of the model. -/
def ConfinedContext.Owes (c : ConfinedContext) (j : JudgedQ) : Duty → Prop
  | .initial p => ∀ v ∈ c.base.starts, j.now p v = .ok true
  | .invariant p => (∀ v ∈ c.base.starts, j.now p v = .ok true) ∧
      ∀ v, c.context.Within v → j.now p v = .ok true ∧ ∀ w ∈ c.base.edges v, j.now p w = .ok true
  | .step p => ∀ v, c.context.Within v → ∀ w ∈ c.base.edges v, w ≠ v → j.over p ⟨v, w⟩ = .ok true
  | .live p => (∀ v, c.context.Within v → ∀ i ∈ p.atoms, ∃ b, (j.about p).truth i v = .ok b) ∧
      ∀ σ, c.context.Behaves σ → c.fairness.Fair σ → (j.about p).Sat σ

/-- The property holds within the constraints. -/
structure ConfinedContext.Holds (c : ConfinedContext) (j : JudgedQ) : Prop where
  begins : ∃ v ∈ c.base.starts, c.context.lets none v = .ok true
  answers : ∀ v, c.context.Within v → c.fairness.Answers v
  closed : ∀ v, c.context.Within v → c.Continues v
  owed : ∀ d ∈ j.duties, c.Owes j d

/-! ## How a property fails -/

/-- A trace, last state first, to a place that the search judges: a raw start, or the end of a raw step from an admitted
trace. The constraints answer there, and nothing older fails on the way or there. They need not admit the last state. -/
def ConfinedContext.Visits (c : ConfinedContext) : List V → Prop
  | [] => False
  | [v] => v ∈ c.base.starts ∧ (∃ b, c.context.lets none v = .ok b) ∧ c.base.sound v = true ∧ c.refined.opens v = .ok none
  | w :: v :: before => c.base.path (v :: before) ∧ c.context.passes (v :: before) = true ∧
      (∀ u ∈ v :: before, c.base.diagnostic u = .ok none) ∧ c.refined.steps.quiet (v :: before) ∧
      c.refined.quiet (v :: before) ∧ w ∈ c.base.edges v ∧ c.context.Settled ⟨v, w⟩ ∧
      c.refined.steps.judge ⟨v, w⟩ = .ok none ∧ c.refined.moves ⟨v, w⟩ = .ok none

/-- The part is false at the end of the trace. -/
def JudgedQ.Fails (j : JudgedQ) : Duty → List V → Prop
  | .initial p, [v] => j.now p v = .ok false
  | .invariant p, w :: _ => j.now p w = .ok false
  | .step p, w :: v :: _ => w ≠ v ∧ j.over p ⟨v, w⟩ = .ok false
  | _, _ => False

/-- A finite trace on which a part fails that is about a state or a step. -/
def ConfinedContext.Breaks (c : ConfinedContext) (j : JudgedQ) (tr : List V) : Prop :=
  c.Visits tr ∧ ∃ d ∈ j.duties, j.Fails d tr

/-- A fair behavior within the constraints on which a part about the whole of it fails, and nothing older. It says nothing of
the states elsewhere. -/
structure ConfinedContext.Refutes (c : ConfinedContext) (j : JudgedQ) (σ : Nat → V) : Prop where
  behaves : c.context.Behaves σ
  clean : ∀ n, c.base.diagnostic (σ n) = .ok none
  opens : c.refined.opens (σ 0) = .ok none
  quiet : ∀ n, c.refined.steps.judge ⟨σ n, σ (n + 1)⟩ = .ok none
  refines : ∀ n, c.refined.moves ⟨σ n, σ (n + 1)⟩ = .ok none
  actions : ∀ n, c.fairness.Answers (σ n)
  fair : c.fairness.Fair σ
  fails : ∃ p, .live p ∈ j.duties ∧ (∀ n, ∀ i ∈ p.atoms, ∃ b, (j.about p).truth i (σ n) = .ok b) ∧ ¬ (j.about p).Sat σ

/-! ## The certified statements -/

def BoundQ (g : Graph) (m : String) (scope : Coverage) (c : ConfinedContext) : Prop :=
  readQ g m = .ok c ∧ c.base.scope = scope

/-- `SafeR`, and each property in `ks` holds within the constraints. -/
def SafeQ (g : Graph) (m : String) (scope : Coverage) (ks : List Occurrence) : Prop :=
  ∃ c, BoundQ g m scope c ∧ c.refined.Safe ∧ ∀ k ∈ ks, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The property at `k` fails at the end of a trace. -/
def BrokenQ (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (tr : List V) : Prop :=
  ∃ c, BoundQ g m scope c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Breaks j tr

/-- The property at `k` fails on the behavior of a lasso. -/
def RefutedQ (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, BoundQ g m scope c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run

/-! ## The older semantics is unchanged -/

theorem readQ_parts {g m c} (h : readQ g m = .ok c) : readR g m .finite = .ok c.refined ∧
    ∃ as, confined g m = .ok (c.model, as) ∧ c.standings = as.map (·.brief) ∧ c.judged = as.filterMap (·.judged) := by
  unfold readQ at h
  split at h <;> try contradiction
  rename_i r read
  split at h <;> try contradiction
  rename_i x as all
  cases h
  exact ⟨read, as, all, rfl, rfl⟩

theorem boundR_of_boundQ {g m scope c} (h : BoundQ g m scope c) : BoundR g m .finite scope c.refined :=
  ⟨(readQ_parts h.1).1, h.2⟩

/-- **Projection.** Judging the properties never makes a model safe that was not. -/
theorem safeR_of_safeQ {g m scope ks} : SafeQ g m scope ks → SafeR g m .finite scope
  | ⟨c, b, safe, _⟩ => ⟨c.refined, boundR_of_boundQ b, safe⟩

theorem safeQ_of_safeR {g m scope c ks} (bound : BoundQ g m scope c) (safe : SafeR g m .finite scope)
    (holds : ∀ k ∈ ks, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j) : SafeQ g m scope ks := by
  obtain ⟨r, b, s⟩ := safe
  cases Except.ok.inj (b.1.symm.trans (readQ_parts bound.1).1)
  exact ⟨c, bound, s, holds⟩

/-- With no property judged it says what `SafeR` says. -/
theorem safeQ_nil {g m scope c} (bound : BoundQ g m scope c) : SafeQ g m scope [] ↔ SafeR g m .finite scope :=
  ⟨safeR_of_safeQ, fun s => safeQ_of_safeR bound s (by simp)⟩

/-! ## Each property is the one that the source writes -/

/-- `j` runs what `q` says, read against `env`, and its duties are the parts of that. -/
structure JudgedQ.Reads (j : JudgedQ) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  duties : dutiesOf j.form.conjuncts = some j.duties
  form : (∃ extra, phraseOf env state q.written = .ok (j.form, extra) ∧ ∃ defs linked, defsOf env = .ok defs ∧
    link { env with funcs := env.funcs ++ extra } (j.form.atoms.map (false, ·.fn)) = .ok linked ∧
    j.table = { linked with defs }) ∨
    ∃ defs p, defsOf env = .ok defs ∧ boundFormula env defs state q.written = some (j.table, p) ∧
      j.form = p.mapAtoms AtomQ.state

/-- A property is judged exactly if it is selected, and then as it is written, under the fairness that the model sets, every
clause of which has an instance and none a view. -/
def AnswerQ.Fits (a : AnswerQ) (plan : Plan) (m : String) (x : Reading) : Prop :=
  match a.judged with
  | .none => a.asked.judged = false
  | some j => a.asked = .selected (j.duties.map (·.matter)) ∧ x.views = [] ∧ x.expansion.vacant = [] ∧
      ∃ env owner state, Sets plan m x env owner state ∧ j.Reads env state a.query

theorem judgedOfQ_reads {env defs state q j} (types : defsOf env = .ok defs) (h : judgedOfQ env defs state q = .ok j) :
    j.Reads env state q := by
  simp only [judgedOfQ, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h
  · split at h <;> try contradiction
    rename_i t p bound
    split at h <;> try contradiction
    rename_i ds parts
    cases h
    exact ⟨rfl, parts, Or.inr ⟨defs, p, types, bound, rfl⟩⟩
  · rename_i f extra read
    split at h <;> try contradiction
    rename_i ds parts
    split at h <;> try contradiction
    rename_i t linked
    cases h
    exact ⟨rfl, parts, Or.inl ⟨extra, read, defs, t, types, linked, rfl⟩⟩

theorem confined_fits {g m plan fs x as} (p : prepare g m = .ok (plan, fs)) (h : confined g m = .ok (x, as)) :
    queries plan = .ok (as.map (·.query)) ∧ (∀ a ∈ as, a.Fits plan m x) ∧ ((∃ a ∈ as, a.judged.isSome) → fs ≠ []) := by
  unfold confined at h
  rw [p] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i qs fair symmetry read fairly _
  have same : ∀ (w : AskedQ), (qs.map (AnswerQ.mk · w .none)).map (·.query) = qs := by simp [Function.comp_def]
  have shut : ∀ (w : AskedQ), w.judged = false → (∀ a ∈ qs.map (AnswerQ.mk · w .none), a.Fits plan m x) ∧
      ((∃ a ∈ qs.map (AnswerQ.mk · w .none), a.judged.isSome) → fs ≠ []) := by
    intro w no
    refine ⟨fun a ha => ?_, by simp⟩
    obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    exact no
  split at h
  · cases h
    exact ⟨by rw [same]; exact read, shut _ rfl⟩
  · rename_i some_
    split at h
    · cases h
      exact ⟨by rw [same]; exact read, shut _ rfl⟩
    · split at h <;> try contradiction
      rename_i env defs owner s
      obtain ⟨reads, types⟩ := scene_reads s
      split at h <;> try contradiction
      rename_i state place
      split at h
      · cases h
        exact ⟨by rw [same]; exact read, shut _ rfl⟩
      · rename_i y fairness
        split at h
        · cases h
          exact ⟨by rw [same]; exact read, shut _ rfl⟩
        · rename_i plainly
          split at h
          · cases h
            exact ⟨by rw [same]; exact read, shut _ rfl⟩
          · rename_i full
            cases h
            have asks : ∀ q, (answerQ env defs state q).query = q := by
              intro q
              unfold answerQ
              split <;> rfl
            refine ⟨by simpa [Function.comp_def, asks] using read, fun a ha => ?_, fun _ => by simpa using some_⟩
            obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
            unfold answerQ
            split
            · rename_i j e
              exact ⟨rfl, by simpa using plainly, by simpa using full, env, owner, state,
                ⟨reads, place, fair, fairly, readingOf_reads types fairness⟩, judgedOfQ_reads types e⟩
            · rfl

/-- **Every property of the source has one standing, in its order, and a judged one is what the source writes** under the
fairness that the model sets. Only a model with constraints has one. -/
theorem attachedQ {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (r : readQ g m = .ok c) :
    ∃ qs, queries plan = .ok qs ∧ c.standings.map (·.1) = qs.map (·.at_) ∧ (c.judged ≠ [] → fs ≠ []) ∧
      ∀ j ∈ c.judged, ∃ q ∈ qs, (q.at_, .selected (j.duties.map (·.matter))) ∈ c.standings ∧
        c.model.views = [] ∧ c.model.expansion.vacant = [] ∧
        ∃ env owner state, Sets plan m c.model env owner state ∧ j.Reads env state q := by
  obtain ⟨_, as, all, standings, judged⟩ := readQ_parts r
  obtain ⟨read, fits, some_⟩ := confined_fits p all
  refine ⟨_, read, by simp [standings, AnswerQ.brief, Function.comp_def], fun none => ?_, fun j hj => ?_⟩
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ none
    rw [judged] at hj
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    exact some_ ⟨a, ha, by simp [e]⟩
  · rw [judged] at hj
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    have fit := fits a ha
    simp only [AnswerQ.Fits, e] at fit
    obtain ⟨yes, rest⟩ := fit
    exact ⟨a.query, List.mem_map.mpr ⟨a, ha, rfl⟩, by rw [standings]; exact List.mem_map.mpr ⟨a, ha, by simp [AnswerQ.brief, yes]⟩,
      rest⟩

/-! ## What the parts mean together -/

theorem Form.value_sat {α} {A : α → Bool} {P : α → V → Prop} {σ : Nat → V} {n} (same : ∀ a, A a = true ↔ P a (σ n)) :
    ∀ {f : Form α}, f.still = true → (f.value A = true ↔ f.Sat P σ n)
  | .atom a, _ => same a
  | .not p, h => by
    rw [Form.value, Form.Sat, ← value_sat same (f := p) h]
    simp
  | .and p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.value, Form.Sat, ← value_sat same h.1, ← value_sat same h.2, Bool.and_eq_true]
  | .or p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.value, Form.Sat, ← value_sat same h.1, ← value_sat same h.2, Bool.or_eq_true]
  | .implies p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    rw [Form.value, Form.Sat, ← value_sat same h.1, ← value_sat same h.2]
    cases p.value A <;> simp

theorem Form.ask_true {α} {T : α → Res Bool} {f : Form α} {b} (h : f.ask T = .ok b) :
    b = f.value fun a => match T a with | .ok b => b | _ => false := by
  unfold Form.ask at h
  split at h <;> cases h
  rfl

/-- A formula about one moment holds at a state exactly if it holds of a behavior that is there. -/
theorem JudgedQ.now_sat {j : JudgedQ} {p : Form Nat} {σ : Nat → V} {n b} (still : p.still = true)
    (h : j.now p (σ n) = .ok b) : b = true ↔ p.Sat (fun i v => (j.about p).truth i v = .ok true) σ n := by
  rw [Form.ask_true h]
  refine Form.value_sat (fun i => ?_) still
  split
  · rename_i b e
    simp [e]
  · rename_i no
    simp only [Bool.false_eq_true, false_iff]
    exact no true

theorem Form.only_still : ∀ {f : Form AtomQ} {q}, f.only = some q → q.still = f.still
  | .atom (.state _), _, h => by cases h; rfl
  | .not p, q, h => by
    obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.mp h
    show a.still = p.still
    exact only_still e
  | .and p q, _, h | .or p q, _, h | .implies p q, _, h => by
    obtain ⟨a, e, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, e', rfl⟩ := Option.map_eq_some_iff.mp h
    simp only [Form.still, only_still e, only_still e']
  | .always p, q, h | .eventually p, q, h => by
    obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl
  | .leadsTo p q, _, h => by
    obtain ⟨a, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨b, _, rfl⟩ := Option.map_eq_some_iff.mp h
    rfl

/-- Is the formula of the duty about one moment, if the duty is? -/
def Duty.still : Duty → Bool
  | .initial p | .invariant p => p.still
  | .step p => p.still
  | .live _ => true

/-- The formula of a duty about one moment has no temporal operator. -/
theorem Form.duty_still {f : Form AtomQ} {d} (h : f.duty = some d) : d.still = true := by
  unfold Form.duty at h
  split at h
  · rename_i p
    by_cases still : p.still = true
    · rw [ite_eq_left still] at h
      cases only : p.only with
      | some q =>
        rw [only] at h
        cases h
        exact (Form.only_still only).trans still
      | none =>
        rw [only] at h
        cases h
        exact still
    · rw [ite_eq_right still] at h
      obtain ⟨a, _, rfl⟩ := Option.map_eq_some_iff.mp h
      rfl
  · obtain ⟨q, only, rfl⟩ := Option.map_eq_some_iff.mp h
    split
    · rename_i still
      exact (Form.only_still only).trans still
    · rfl

theorem dutiesOf_mem : ∀ {ps ds}, dutiesOf ps = some ds → ∀ d ∈ ds, ∃ p ∈ ps, Form.duty p = some d
  | [], _, h, _, m => by cases h; cases m
  | p :: ps, ds, h, d, m => by
    obtain ⟨x, one, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨xs, more, rfl⟩ := Option.map_eq_some_iff.mp h
    rcases List.mem_cons.mp m with rfl | m
    · exact ⟨p, List.mem_cons_self, one⟩
    · obtain ⟨q, hq, e⟩ := dutiesOf_mem more d m
      exact ⟨q, List.mem_cons_of_mem _ hq, e⟩

theorem Context.Behaves.within {c : Context} {σ} (h : c.Behaves σ) : ∀ n, c.Within (σ n)
  | 0 => .start h.raw h.admitted
  | n + 1 => by
    rcases h.runs n with e | ⟨raw, ok⟩
    · exact e ▸ h.within n
    · exact .step (h.within n) raw ok

/-- What a part says of one behavior. -/
def JudgedQ.On (j : JudgedQ) (σ : Nat → V) : Duty → Prop
  | .initial p => j.now p (σ 0) = .ok true
  | .invariant p => ∀ n, j.now p (σ n) = .ok true
  | .step p => ∀ n, σ (n + 1) ≠ σ n → j.over p ⟨σ n, σ (n + 1)⟩ = .ok true
  | .live p => (j.about p).Sat σ

/-- **A property that holds holds of every fair behavior within the constraints.** The parts about states and steps ask for more,
beyond the constraints. -/
theorem ConfinedContext.Holds.on {c : ConfinedContext} {j : JudgedQ} (h : c.Holds j) {σ} (behaves : c.context.Behaves σ)
    (fair : c.fairness.Fair σ) : ∀ d ∈ j.duties, j.On σ d := by
  intro d hd
  have owed := h.owed d hd
  cases d with
  | initial p => exact owed _ behaves.raw
  | invariant p => exact fun n => (owed.2 _ (behaves.within n)).1
  | step p =>
      intro n no
      rcases behaves.runs n with e | ⟨raw, _⟩
      · exact absurd e no
      · exact owed _ (behaves.within n) _ raw no
  | live p => exact owed.2 σ behaves fair

/-! ## Never both -/

theorem ConfinedContext.exclusive_trace {c : ConfinedContext} {j : JudgedQ} {tr} (h : c.Holds j) : ¬ c.Breaks j tr := by
  rintro ⟨visits, d, hd, fails⟩
  have owed := h.owed d hd
  unfold JudgedQ.Fails at fails
  split at fails
  · have := owed _ visits.1
    rw [fails] at this
    cases this
  · rename_i p w rest
    have : j.now p w = .ok true := by
      cases rest with
      | nil => exact owed.1 _ visits.1
      | cons v before => exact (owed.2 v (path_within visits.1 visits.2.1)).2 _ visits.2.2.2.2.2.1
    rw [fails] at this
    cases this
  · have := owed _ (path_within visits.1 visits.2.1) _ visits.2.2.2.2.2.1 fails.1
    rw [fails.2] at this
    cases this
  · exact fails

theorem ConfinedContext.exclusive_loop {c : ConfinedContext} {j : JudgedQ} {σ} (h : c.Holds j) : ¬ c.Refutes j σ := by
  intro r
  obtain ⟨p, hp, _, no⟩ := r.fails
  exact no ((h.owed _ hp).2 σ r.behaves r.fair)

theorem nodup_map_inj {α β} {f : α → β} : ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs → f a = f b → a = b
  | x :: xs, h, a, b, ha, hb, e => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with p | ia <;> rcases List.mem_cons.mp hb with q | ib
    · exact p.trans q.symm
    · exact absurd (List.mem_map.mpr ⟨b, ib, e.symm.trans (congrArg f p)⟩) h.1
    · exact absurd (List.mem_map.mpr ⟨a, ia, e.trans (congrArg f q)⟩) h.1
    · exact nodup_map_inj h.2 ia ib e

/-- A place among the judged properties is one of them. -/
theorem judgedQ_unique {g m c} (r : readQ g m = .ok c) {a b} (ha : a ∈ c.judged) (hb : b ∈ c.judged) (e : a.at_ = b.at_) :
    a = b := by
  obtain ⟨_, as, all, _, judged⟩ := readQ_parts r
  cases p : prepare g m with
  | error w => simp only [confined, p] at all; cases all
  | ok x =>
    obtain ⟨plan, fs⟩ := x
    obtain ⟨read, fits, _⟩ := confined_fits p all
    have places := queries_distinct read
    rw [judged] at ha hb
    obtain ⟨x, hx, ex⟩ := List.mem_filterMap.mp ha
    obtain ⟨y, hy, ey⟩ := List.mem_filterMap.mp hb
    have fx := fits x hx
    have fy := fits y hy
    simp only [AnswerQ.Fits, ex] at fx
    simp only [AnswerQ.Fits, ey] at fy
    obtain ⟨_, _, _, _, _, _, _, rx⟩ := fx
    obtain ⟨_, _, _, _, _, _, _, ry⟩ := fy
    have same : x.query.at_ = y.query.at_ := rx.place.symm.trans (e.trans ry.place)
    have : x = y := by
      rw [List.map_map] at places
      exact nodup_map_inj places hx hy same
    subst this
    exact Option.some.inj (ex.symm.trans ey)

/-- No property holds and fails, at a state, on a step or on a behavior. -/
theorem exclusiveQ {g m scope scope' ks k tr} (safe : SafeQ g m scope ks) (mem : k ∈ ks) : ¬ BrokenQ g m scope' k tr := by
  rintro ⟨d, hd, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, at_, h⟩ := holds k mem
  cases judgedQ_unique hc.1 hj hi (at_.trans place.symm)
  exact ConfinedContext.exclusive_trace h bad

theorem exclusiveQ_loop {g m scope scope' ks k l} (safe : SafeQ g m scope ks) (mem : k ∈ ks) : ¬ RefutedQ g m scope' k l := by
  rintro ⟨d, hd, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, at_, h⟩ := holds k mem
  cases judgedQ_unique hc.1 hj hi (at_.trans place.symm)
  exact ConfinedContext.exclusive_loop h bad

/-- Without a fair behavior from some state within the constraints no property holds, whatever it is about. -/
theorem unclosedQ {c : ConfinedContext} {j : JudgedQ} {v} (inside : c.context.Within v) (stuck : ¬ c.Continues v) :
    ¬ c.Holds j := fun h => stuck (h.closed v inside)

end F0.V11
