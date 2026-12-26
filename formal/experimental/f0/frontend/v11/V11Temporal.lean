import V11Refine

/-!
# Temporal properties and fairness

`properties = [..]` asks that every fair behavior of the model satisfies a formula, and `fairness` says which
behaviors are fair. The state semantics leaves both out, and that does not change: a property is judged here,
beside what `readR` gives by its finite route.

As in the Rust lowering and engine (`lower.rs`, `properties.rs`, `search.rs`, `live.rs`):

- a behavior is infinite. It starts in a start of the model, and each step is one of `next` or leaves the state
  as it is. So every state may stutter, one with successors too, and a terminal state stutters forever;
- an action of a fairness clause is enabled where it gives a state other than the present one, also one that
  `next` does not give. It is taken by a step to such a state, whatever action of `next` made the step;
- weak fairness: the action is disabled again and again, or taken again and again. Strong fairness: it is
  disabled from some point on, or taken again and again;
- a property holds only if a fair behavior starts in every reachable state (RFD 0006). Otherwise the fairness
  rules out finite behaviors, and the answer could be vacuous. A fair behavior that breaks the property stands
  without that.

What this file has no meaning for stays open, and says so: a model with constraints or a symmetry, a predicate
of a step, a binder in a formula or a fairness, a view (`changes:`), an action given as a closure, and every
operator but `always`, `eventually`, `leads_to` and the Boolean ones.

This file is a part of the statement. What checks a certificate is in `V11TemporalCert`, and nothing here may
import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Formulas -/

/-- A formula over atoms `α`, which are predicates of one state. -/
inductive Form (α : Type) where
  | atom (a : α)
  | not (p : Form α)
  | and (p q : Form α)
  | or (p q : Form α)
  | implies (p q : Form α)
  | always (p : Form α)
  | eventually (p : Form α)
  | leadsTo (p q : Form α)
  deriving DecidableEq, Repr

/-- Does the formula hold of the behavior `σ` from its place `n` on? -/
def Form.Sat {α} (P : α → V → Prop) (σ : Nat → V) : Form α → Nat → Prop
  | .atom a, n => P a (σ n)
  | .not p, n => ¬ p.Sat P σ n
  | .and p q, n => p.Sat P σ n ∧ q.Sat P σ n
  | .or p q, n => p.Sat P σ n ∨ q.Sat P σ n
  | .implies p q, n => p.Sat P σ n → q.Sat P σ n
  | .always p, n => ∀ m, n ≤ m → p.Sat P σ m
  | .eventually p, n => ∃ m, n ≤ m ∧ p.Sat P σ m
  | .leadsTo p q, n => ∀ m, n ≤ m → p.Sat P σ m → ∃ k, m ≤ k ∧ q.Sat P σ k

def Form.atoms {α} : Form α → List α
  | .atom a => [a]
  | .not p | .always p | .eventually p => p.atoms
  | .and p q | .or p q | .implies p q | .leadsTo p q => p.atoms ++ q.atoms

/-- Is it about one state only? -/
def Form.still {α} : Form α → Bool
  | .atom _ => true
  | .not p => p.still
  | .and p q | .or p q | .implies p q => p.still && q.still
  | .always _ | .eventually _ | .leadsTo _ _ => false

/-- The parts of a property. The engine checks each in its own way, and all of them must hold. -/
def Form.conjuncts {α} : Form α → List (Form α)
  | .and p q => p.conjuncts ++ q.conjuncts
  | p => [p]

/-- What a part is about. The engine also knows steps: a predicate of a step is not read here. -/
inductive Part where
  /-- The first state. -/
  | initial
  /-- Every state. -/
  | invariant
  /-- The behavior as a whole. -/
  | live
  deriving DecidableEq, Repr

def Form.part {α} : Form α → Part
  | .always p => if p.still then .invariant else .live
  | p => if p.still then .initial else .live

def Form.parts {α} (f : Form α) : List Part := f.conjuncts.map (·.part)

/-! ## Reading the source -/

/-- The owner and the name of a function. A free function has no owner. -/
def pathTo : Path → Option (String × String)
  | ⟨[f], _⟩ => some ("", f.text)
  | ⟨[o, f], _⟩ => some (o.text, f.text)
  | _ => none

/-- A path to a function that gives a formula: its owner and the formula. `ret` is `Temporal` or `Fairness`. -/
def formulaAt (env : Env) (ret : String) (p : Path) : Option (String × Expr) :=
  match pathTo p with
  | none => none
  | some (o, name) => match callable env.funcs o name with
    | some (_, ⟨_, .fn, _, none, [], t, .mk [] tail _, _, []⟩) =>
      if typeName? t == some ret then some (o, tail) else none
    | _ => none

/-- The one state that a predicate or an action takes, by its place among the declarations. -/
def takesState (env : Env) (state : Nat) (owner : String) (f : FnItem) : M Bool := do
  match ← parameters (scopeOf env ⟨owner, f⟩) ⟨owner, f⟩ with
  | [(_, t)] => pure (sameTy depth t (.data state))
  | _ => pure false

/-- A predicate of one state that a path names, by its place among the functions. -/
def predicateAt (env : Env) (state : Nat) (p : Path) (s : Span) : M Nat := do
  let some (o, name) := pathTo p | no "predicate path" s
  let some (i, f) := callable env.funcs o name | throw (.name name)
  unless f.typeParams.isEmpty && (← takesState env state o f) do no "predicate of one state" s
  match ← result env o f with
  | .bool => pure i
  | _ => no "predicate of one state" s

/-- The parameter that a pattern reads. No source can write this name. -/
def stateName (i : Nat) (at_ : Span) : Ident := ⟨"state?" ++ toString i, at_⟩

/-- As for the engine's lifted predicate, name every state before binding
any pattern. The ordinary let reader checks that the pattern is total. -/
def stateParam (i : Nat) : ClosureParam → Ident × Option TypeExpr × List Stmt
  | .mk (.mk (.path ⟨[x], _⟩) _) t _ => (x, t, [])
  | .mk p t a =>
    let x := stateName i a
    (x, t, [.let_ p none (.mk (.path ⟨[x], a⟩) a) a])

def predicateBody (lets : List Stmt) (body : Expr) : Expr :=
  match lets, body with
  | [], _ => body
  | _, .mk _ a => .mk (.block (.mk lets body a)) a

def statePredicate {α : Type} (read : Ident → Option TypeExpr → Option TypeExpr → Expr → α)
    (p : ClosureParam) (ret : Option TypeExpr) (body : Expr) : α :=
  let (x, t, lets) := stateParam 0 p
  read x t ret (predicateBody lets body)

def stepPredicate {α : Type}
    (read : Ident → Ident → Option TypeExpr → Option TypeExpr → Option TypeExpr → Expr → α)
    (p q : ClosureParam) (ret : Option TypeExpr) (body : Expr) : α :=
  let (x, t, first) := stateParam 0 p
  let (y, u, second) := stateParam 1 q
  read x y t u ret (predicateBody (first ++ second) body)

/-- A predicate written in place, as a function. Its name cannot be written in source. It joins the functions
at the end, so no name finds another function than before. -/
def inlined (env : Env) (state : Nat) (owner : String) (x : Ident) (t ret : Option TypeExpr) (body : Expr)
    (s : Span) : M Callable := do
  let some (name, _) := nth env.decls state | throw (.frame "state type")
  let plainly := fun (n : String) => TypeExpr.mk (.path ⟨[⟨n, s⟩], s⟩ []) s
  let t := t.getD (plainly name)
  unless sameTy depth (← typeOf { env with owner } depth t) (.data state) do no "predicate of one state" s
  if let some r := ret then
    unless sameTy depth (← typeOf { env with owner } depth r) .bool do no "predicate of one state" s
  pure ⟨owner, {
    isSpec := false, kind := .fn, name := ⟨"inline predicate", s⟩, selfParam := none, params := [.mk x t s]
    ret := plainly "Bool", body := .mk [] body s, span := s }⟩

/-- Operators of the past and of branching time. The engine takes such a call for the operator, whatever the
source declares. -/
def otherOperators : List String :=
  ["once", "historically", "previously", "weak_previously", "prev_distinct", "since", "possibly", "possibly_fair",
   "always_branch", "inevitably", "potentially_always", "possibly_next"]

/-- A formula nests this many named ones at most, as in the engine. -/
def namedDepth : Nat := 32

/-- A formula as the source writes it. An atom is a place among the functions of `env` followed by `extra`, which
has the predicates written in place. `d` counts the named formulas around this one. -/
def formula (env : Env) (state : Nat) : Nat → Nat → String → List Callable → Expr → M (Form Nat × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, owner, extra, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    let one := fun (f : Form Nat → Form Nat) (e : Expr) => do
      let (p, extra) ← formula env state n d owner extra e
      pure (f p, extra)
    let two := fun (f : Form Nat → Form Nat → Form Nat) (a b : Expr) => do
      let (p, extra) ← formula env state n d owner extra a
      let (q, extra) ← formula env state n d owner extra b
      pure (f p q, extra)
    let inline := fun (x : Ident) (t ret : Option TypeExpr) (body : Expr) => do
      let f ← inlined env state owner x t ret body s
      pure (Form.atom (env.funcs.length + extra.length), extra ++ [f])
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => formula env state n (d + 1) o extra e
      | none => do pure (.atom (← predicateAt env state p s), extra)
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
        | some (o, e) => formula env state n (d + 1) o extra e
        | none => no "temporal formula" s
      | _, _ => no "temporal operator" s
    | .unary .not e => one .not e
    | .binary .and a b => two .and a b
    | .binary .or a b => two .or a b
    | .binary .implies a b => two .implies a b
    | .block (.mk [] e _) => one id e
    | .closure [.mk x t _] body => inline x (some t) none body
    | .lambda .fn [p] ret body => statePredicate inline p ret body
    | _ => no "temporal formula" s

/-- One entry of `properties`. A path must name a function to `Temporal`: a predicate alone is no property. -/
def property (env : Env) (state : Nat) : Expr → M (Form Nat × List Callable)
  | .mk (.path p) s => match formulaAt env "Temporal" p with
    | some (o, e) => formula env state elabFuel 0 o [] e
    | none => no "a function to Temporal" s
  | e => formula env state elabFuel 0 "" [] e

/-- A clause of the fairness, with its action by its place among the actions. -/
structure Clause where
  strong : Bool
  act : Nat
  deriving DecidableEq, Repr

/-- An action of one state alone that a path names, by its place among the actions. -/
def actionAt (env : Env) (state : Nat) : Expr → M Nat
  | .mk (.path p) s => do
    let some (o, name) := pathTo p | no "action path" s
    let some (i, f) := callable env.acts o name | throw (.name name)
    unless f.typeParams.isEmpty && (← takesState env state o f) &&
      sameTy depth (← result env o f) (.data state) do no "an action of one state" s
    pure i
  | .mk _ s => no "an action of one state" s

/-- The clauses of a fairness as the source writes it, in its order. -/
def clauses (env : Env) (state : Nat) : Nat → Nat → Expr → M (List Clause)
  | 0, _, _ => .error .fuel
  | n + 1, d, .mk k s =>
    if Nat.blt namedDepth d then no "a fairness that refers to itself" s else
    match k with
    | .seq es => do pure (← es.mapM (clauses env state n d)).flatten
    | .path p => match formulaAt env "Fairness" p with
      | some (_, e) => clauses env state n (d + 1) e
      | none => no "a function to Fairness" s
    | .call (.mk (.path p) _) args => match p.segments, args with
      | [f], [.mk none a] =>
        if f.text == "weakly_fair" then do pure [⟨false, ← actionAt env state a⟩] else
        if f.text == "strongly_fair" then do pure [⟨true, ← actionAt env state a⟩] else no "fairness" s
      | _, [] => match formulaAt env "Fairness" p with
        | some (_, e) => clauses env state n (d + 1) e
        | none => no "a function to Fairness" s
      | _, _ => no "fairness" s
    | _ => no "fairness" s

/-- A setting that the state semantics leaves out, with its position. The plan lists it, an empty one too. -/
def leftOut (p : Plan) (key : String) : Except String (Option (Nat × Expr)) :=
  match p.view.metadata.excluded.filter (sets [key] ·.1) with
  | [] => .ok none
  | [(.set _ e _, i)] => .ok (some (i, e))
  | _ => throw (key ++ " setting")

/-- One entry of `properties`: its place, and what it says, with its names resolved by the linker. Two that ask
the same differ in their places. -/
structure Query where
  at_ : Occurrence
  written : Expr

def queriesFrom (i : Nat) : Nat → List Expr → List Query
  | _, [] => []
  | k, e :: es => ⟨⟨i, k⟩, e⟩ :: queriesFrom i (k + 1) es

/-- Every property of the model in source order. -/
def queries (p : Plan) : Except String (List Query) :=
  match leftOut p "properties" with
  | .error e => .error e
  | .ok none => .ok []
  | .ok (some (i, .mk (.seq es) _)) => .ok (queriesFrom i 0 es)
  | .ok (some _) => .error "properties setting"

/-! ## Which properties are judged -/

/-- What becomes of a property. Every other answer than `selected` leaves it open. -/
inductive AskedT where
  /-- It is judged, and these are its parts. -/
  | selected (parts : List Part)
  /-- The model has constraints of states or steps. -/
  | constrained
  /-- The model states a symmetry. -/
  | reduced
  /-- There is no meaning here for the fairness of the model, which every property is about. -/
  | unfair (why : Gap)
  /-- There is no meaning here for the property itself. -/
  | unsupported (why : Gap)
  deriving DecidableEq

def AskedT.judged : AskedT → Bool
  | .selected _ => true
  | _ => false

/-- A judged property. Its atoms are functions of a table of its own, compiled against the declarations of the
model, as for a refinement. -/
structure JudgedT where
  at_ : Occurrence
  table : Prog
  form : Form Nat

/-- The fairness of the model, with its actions on a table of its own. Without clauses every behavior is fair. -/
structure Fairness where
  table : Prog
  clauses : List Clause

def Fairness.none : Fairness := ⟨⟨[], [], []⟩, []⟩

/-- The fairness that the model sets, or none. -/
def fairnessOf (env : Env) (defs : Defs) (state : Nat) (set : Option (Nat × Expr)) : M Fairness :=
  match set with
  | .none => pure .none
  | some (_, e) => do
    let ks ← clauses env state elabFuel 0 e
    let t ← link env (ks.map (true, ·.act))
    pure ⟨{ t with defs }, ks⟩

def judgedOfT (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedT := do
  let (f, extra) ← property env state q.written
  let t ← link { env with funcs := env.funcs ++ extra } (f.atoms.map (false, ·))
  pure ⟨q.at_, { t with defs }, f⟩

structure Answer where
  query : Query
  asked : AskedT
  judged : Option JudgedT

def Answer.brief (a : Answer) : Occurrence × AskedT := (a.query.at_, a.asked)

def answerTo (env : Env) (defs : Defs) (state : Nat) (q : Query) : Answer :=
  match judgedOfT env defs state q with
  | .ok j => ⟨q, .selected j.form.parts, some j⟩
  | .error w => ⟨q, .unsupported w, .none⟩

/-- Every property with what becomes of it, and the fairness that they are judged under. -/
def answers (g : Graph) (m : String) : Except Refusal (Fairness × List Answer) :=
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (plan, fs) => match queries plan, leftOut plan "fairness", leftOut plan "symmetry" with
    | .error e, _, _ | _, .error e, _ | _, _, .error e => .error (.admission e)
    | .ok [], _, _ => .ok (.none, [])
    | .ok qs, .ok fair, .ok symmetry =>
      if !fs.isEmpty then .ok (.none, qs.map (⟨·, .constrained, .none⟩)) else
      if symmetry.isSome then .ok (.none, qs.map (⟨·, .reduced, .none⟩)) else
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | .none => .error (.gap (.name owner))
        | some state => match fairnessOf env defs state fair with
          | .error w => .ok (.none, qs.map (⟨·, .unfair w, .none⟩))
          | .ok f => .ok (f, qs.map (answerTo env defs state))

structure TemporalContext where
  /-- What `readR` gives by the finite route. It alone decides the states, the steps and the refinements. -/
  refined : RefineContext
  fairness : Fairness
  /-- Every property in source order, with what becomes of it. -/
  standings : List (Occurrence × AskedT)
  /-- The judged ones, in the same order. -/
  judged : List JudgedT

/-- The entry point for a model whose properties are judged. -/
def readT (g : Graph) (m : String) : Except Refusal TemporalContext :=
  match readR g m .finite with
  | .error e => .error e
  | .ok c => match answers g m with
    | .error e => .error e
    | .ok (f, as) => .ok ⟨c, f, as.map (·.brief), as.filterMap (·.judged)⟩

/-! ## Behaviors -/

/-- A step of a behavior: one of `next`, or none at all. -/
def Program.Moves (p : Program) (v w : V) : Prop := w = v ∨ w ∈ p.edges v

/-- An infinite run, from wherever it starts. -/
def Program.Runs (p : Program) (σ : Nat → V) : Prop := ∀ n, p.Moves (σ n) (σ (n + 1))

/-- A run from a start of the model. -/
def Program.Behaves (p : Program) (σ : Nat → V) : Prop := σ 0 ∈ p.starts ∧ p.Runs σ

/-- The states other than `v` that the action of a clause gives from `v`. A fault in any branch is a fault. -/
def Fairness.changes (f : Fairness) (k : Clause) (v : V) : Res (List V) :=
  match (run f.table budget [] (.call k.act [.lit v])).whole with
  | .ok ws => .ok (ws.filter (!v.same ·))
  | .fault => .fault
  | .gap g => .gap g

/-- The action has a meaning at `v` and changes nothing there. -/
def Fairness.Disabled (f : Fairness) (k : Clause) (v : V) : Prop := f.changes k v = .ok []

/-- The step from `v` to `w` is one that the action allows and that changes the state. -/
def Fairness.Takes (f : Fairness) (k : Clause) (v w : V) : Prop := ∃ ws, f.changes k v = .ok ws ∧ w ∈ ws

/-- What one clause asks of a run. -/
def Fairness.Keeps (f : Fairness) (σ : Nat → V) (k : Clause) : Prop :=
  (match k.strong with
    | false => ∀ n, ∃ m, n ≤ m ∧ f.Disabled k (σ m)
    | true => ∃ n, ∀ m, n ≤ m → f.Disabled k (σ m)) ∨
  ∀ n, ∃ m, n ≤ m ∧ f.Takes k (σ m) (σ (m + 1))

/-- Every clause of the fairness is kept. -/
def Fairness.Fair (f : Fairness) (σ : Nat → V) : Prop := ∀ k ∈ f.clauses, f.Keeps σ k

def JudgedT.truth (j : JudgedT) (i : Nat) (v : V) : Res Bool :=
  match eval j.table budget [] (.call i [.lit v]) with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .fault
  | .gap g => .gap g

/-- The property holds of a behavior. An atom that faults is not true, so `Answers` is asked as well wherever
this is. -/
def JudgedT.Sat (j : JudgedT) (σ : Nat → V) : Prop := j.form.Sat (fun i v => j.truth i v = .ok true) σ 0

abbrev TemporalContext.base (c : TemporalContext) : Program := c.refined.steps.context.base

/-- Every predicate of the property and every action of the fairness has a meaning at `v`, without a fault. -/
structure TemporalContext.Answers (c : TemporalContext) (j : JudgedT) (v : V) : Prop where
  atoms : ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b
  actions : ∀ k ∈ c.fairness.clauses, ∃ ws, c.fairness.changes k v = .ok ws

/-- A fair behavior goes on from `v`. -/
def TemporalContext.Continues (c : TemporalContext) (v : V) : Prop :=
  ∃ σ, σ 0 = v ∧ c.base.Runs σ ∧ c.fairness.Fair σ

/-- The property holds. By `closed` it is about every reachable state. -/
structure TemporalContext.Holds (c : TemporalContext) (j : JudgedT) : Prop where
  answers : ∀ v, Reached c.base v → c.Answers j v
  closed : ∀ v, Reached c.base v → c.Continues v
  sat : ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ

/-- The behavior `σ` is fair and does not satisfy the property. Nothing else fails on it: no state, no step
property and no refinement, which come first. -/
structure TemporalContext.Refutes (c : TemporalContext) (j : JudgedT) (σ : Nat → V) : Prop where
  behaves : c.base.Behaves σ
  clean : ∀ n, c.base.diagnostic (σ n) = .ok none
  opens : c.refined.opens (σ 0) = .ok none
  quiet : ∀ n, c.refined.steps.judge ⟨σ n, σ (n + 1)⟩ = .ok none
  refines : ∀ n, c.refined.moves ⟨σ n, σ (n + 1)⟩ = .ok none
  answers : ∀ n, c.Answers j (σ n)
  fair : c.fairness.Fair σ
  fails : ¬ j.Sat σ

/-! ## Lassos -/

/-- A sequence that ends in a loop, first element first: `stem`, and then `head :: tail` again and again. -/
structure Loop (α : Type) where
  stem : List α
  head : α
  tail : List α
  deriving DecidableEq

/-- The element at place `n` of `stem` followed by the loop forever. -/
def Loop.after {α} (head : α) (tail : List α) : List α → Nat → α
  | [], n => (head :: tail)[n % (tail.length + 1)]'(Nat.mod_lt _ (Nat.succ_pos _))
  | x :: _, 0 => x
  | _ :: xs, n + 1 => after head tail xs n

def Loop.run {α} (l : Loop α) (n : Nat) : α := Loop.after l.head l.tail l.stem n

/-- How the trace of the engine goes on after its last state. -/
inductive Ending where
  /-- The last state stutters forever. -/
  | stutters
  /-- The last state steps back to the one at place `to`, counted from 0. -/
  | back (to : Nat)
  deriving DecidableEq, Repr

/-- The trace of the engine: the states in order, each of them once. -/
def Loop.states {α} (l : Loop α) : List α := l.stem ++ l.head :: l.tail

def Loop.ending {α} (l : Loop α) : Ending := if l.tail.isEmpty then .stutters else .back l.stem.length

/-- The lasso of a trace. A place outside of the trace gives none. -/
def Loop.of {α} (states : List α) (e : Ending) : Option (Loop α) :=
  let to := match e with | .stutters => states.length - 1 | .back to => to
  match states.drop to with
  | [] => none
  | x :: xs => some ⟨states.take to, x, xs⟩

/-! ## The certified statements -/

def BoundT (g : Graph) (m : String) (scope : Coverage) (c : TemporalContext) : Prop :=
  readT g m = .ok c ∧ c.base.scope = scope

/-- `SafeR`, and each property in `ks` holds. `TemporalStatementV11` says what a claim covers. -/
def SafeT (g : Graph) (m : String) (scope : Coverage) (ks : List Occurrence) : Prop :=
  ∃ c, BoundT g m scope c ∧ c.refined.Safe ∧ ∀ k ∈ ks, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The property at `k` fails on the behavior of a lasso. -/
def ViolationT (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, BoundT g m scope c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run

/-! ## The older semantics is unchanged -/

theorem readT_parts {g m c} (h : readT g m = .ok c) : readR g m .finite = .ok c.refined ∧
    ∃ as, answers g m = .ok (c.fairness, as) ∧ c.standings = as.map (·.brief) ∧
      c.judged = as.filterMap (·.judged) := by
  unfold readT at h
  split at h <;> try contradiction
  rename_i r read
  split at h <;> try contradiction
  rename_i f as all
  cases h
  exact ⟨read, as, all, rfl, rfl⟩

theorem boundR_of_boundT {g m scope c} (h : BoundT g m scope c) : BoundR g m .finite scope c.refined :=
  ⟨(readT_parts h.1).1, h.2⟩

/-- **Projection.** Judging the properties never makes a model safe that was not. -/
theorem safeR_of_safeT {g m scope ks} : SafeT g m scope ks → SafeR g m .finite scope
  | ⟨c, b, safe, _⟩ => ⟨c.refined, boundR_of_boundT b, safe⟩

/-- A proof of `SafeR` is the first part of `SafeT`, as it stands. -/
theorem safeT_of_safeR {g m scope c ks} (bound : BoundT g m scope c) (safe : SafeR g m .finite scope)
    (holds : ∀ k ∈ ks, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j) : SafeT g m scope ks := by
  obtain ⟨r, b, s⟩ := safe
  cases Except.ok.inj (b.1.symm.trans (readT_parts bound.1).1)
  exact ⟨c, bound, s, holds⟩

/-- With no property judged it says what `SafeR` says, of a model whose properties can be read. -/
theorem safeT_nil {g m scope c} (bound : BoundT g m scope c) :
    SafeT g m scope [] ↔ SafeR g m .finite scope :=
  ⟨safeR_of_safeT, fun s => safeT_of_safeR bound s (by simp)⟩

/-! ## Each property is the one that the source writes -/

theorem queriesFrom_places {i} : ∀ {k es},
    (queriesFrom i k es).map (·.at_) = (List.range' k es.length).map (⟨i, ·⟩) ∧
      (queriesFrom i k es).map (·.written) = es
  | _, [] => ⟨rfl, rfl⟩
  | k, e :: es => by
    obtain ⟨places, all⟩ := @queriesFrom_places i (k + 1) es
    simp [queriesFrom, places, all, List.range'_succ]

/-- The properties are the entries of the setting, all of them and in its order, and their places count
from 0. -/
theorem queries_ok {p qs} (h : queries p = .ok qs) : qs = [] ∧ leftOut p "properties" = .ok none ∨
    ∃ i es s, leftOut p "properties" = .ok (some (i, .mk (.seq es) s)) ∧ qs.map (·.written) = es ∧
      qs.map (·.at_) = (List.range es.length).map (⟨i, ·⟩) := by
  unfold queries at h
  split at h <;> try contradiction
  · rename_i e
    cases h
    exact .inl ⟨rfl, e⟩
  · rename_i i es s e
    cases h
    exact .inr ⟨i, es, s, e, queriesFrom_places.2, by rw [queriesFrom_places.1, List.range_eq_range']⟩

theorem queries_distinct {p qs} (h : queries p = .ok qs) : (qs.map (·.at_)).Nodup := by
  rcases queries_ok h with ⟨rfl, _⟩ | ⟨i, es, _, _, _, places⟩
  · simp
  · rw [places]
    exact List.pairwise_map.mpr (List.nodup_range.imp fun e k => e (Occurrence.mk.inj k).2)

/-- `j` runs what `q` says, read against `env`: its atoms are the functions that the source names or writes in
place, compiled into its table. -/
structure JudgedT.Reads (j : JudgedT) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  form : ∃ extra, property env state q.written = .ok (j.form, extra) ∧ ∃ defs linked, defsOf env = .ok defs ∧
    link { env with funcs := env.funcs ++ extra } (j.form.atoms.map (false, ·)) = .ok linked ∧
    j.table = { linked with defs }

/-- `f` has the clauses that the setting of the model says, all of them and in its order. -/
def Fairness.Reads (f : Fairness) (env : Env) (state : Nat) : Option (Nat × Expr) → Prop
  | .none => f = .none
  | some (_, e) => F0.V11.clauses env state elabFuel 0 e = .ok f.clauses ∧ ∃ defs linked, defsOf env = .ok defs ∧
      link env (f.clauses.map (true, ·.act)) = .ok linked ∧ f.table = { linked with defs }

/-- A property is judged exactly if it is selected, and then as it is written. -/
def Answer.Fits (a : Answer) (plan : Plan) (m : String) (f : Fairness) : Prop :=
  match a.judged with
  | .none => a.asked.judged = false
  | some j => a.asked = .selected j.form.parts ∧ ∃ env owner state fair, F0.V11.Reads plan m env owner ∧
      declAt env owner = some state ∧ j.Reads env state a.query ∧ leftOut plan "fairness" = .ok fair ∧
      f.Reads env state fair

theorem judgedOfT_reads {env defs state q j} (types : defsOf env = .ok defs)
    (h : judgedOfT env defs state q = .ok j) : j.Reads env state q := by
  simp only [judgedOfT, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i x read
  obtain ⟨f, extra⟩ := x
  dsimp only at h
  split at h <;> try contradiction
  rename_i t linked
  cases h
  exact ⟨rfl, extra, read, defs, t, types, linked, rfl⟩

theorem fairnessOf_reads {env defs state fair f} (types : defsOf env = .ok defs)
    (h : fairnessOf env defs state fair = .ok f) : f.Reads env state fair := by
  unfold fairnessOf at h
  split at h
  · cases h
    exact (rfl : Fairness.none = .none)
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i ks read
    split at h <;> try contradiction
    rename_i t linked
    cases h
    exact ⟨read, defs, t, types, linked, rfl⟩

/-- Every property of the source has one answer, in its order, and each answer fits. A property is judged only
without constraints. -/
theorem answers_fits {g m plan fs f as} (p : prepare g m = .ok (plan, fs)) (h : answers g m = .ok (f, as)) :
    queries plan = .ok (as.map (·.query)) ∧ (∀ a ∈ as, a.Fits plan m f) ∧
      ((∃ a ∈ as, a.judged.isSome) → fs = []) := by
  unfold answers at h
  rw [p] at h
  dsimp only at h
  split at h <;> try contradiction
  · rename_i none _ _
    cases h
    exact ⟨none, by simp, by simp⟩
  · rename_i qs fair symmetry _ _ _ _
    have read : queries plan = .ok qs := by assumption
    have fairly : leftOut plan "fairness" = .ok fair := by assumption
    have same : ∀ (x : AskedT), (qs.map (Answer.mk · x .none)).map (·.query) = qs := by simp [Function.comp_def]
    have fits : ∀ (x : AskedT), x.judged = false → ∀ a ∈ qs.map (Answer.mk · x .none), a.Fits plan m f := by
      intro x no a ha
      obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      exact no
    have none : ∀ (x : AskedT), (∃ a ∈ qs.map (Answer.mk · x .none), a.judged.isSome) → fs = [] := by simp
    split at h
    · cases h
      exact ⟨by rw [same]; exact read, fits _ rfl, none _⟩
    · rename_i free
      split at h
      · cases h
        exact ⟨by rw [same]; exact read, fits _ rfl, none _⟩
      · split at h <;> try contradiction
        rename_i env defs owner s
        obtain ⟨reads, types⟩ := scene_reads s
        split at h <;> try contradiction
        rename_i state place
        split at h
        · cases h
          exact ⟨by rw [same]; exact read, fits _ rfl, none _⟩
        · rename_i f' fairness
          cases h
          have asks : ∀ q, (answerTo env defs state q).query = q := by
            intro q
            unfold answerTo
            split <;> rfl
          refine ⟨by simpa [Function.comp_def, asks] using read, fun a ha => ?_, fun _ => by simpa using free⟩
          obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
          unfold answerTo
          split
          · rename_i j e
            exact ⟨rfl, env, owner, state, fair, reads, place, judgedOfT_reads types e, fairly,
              fairnessOf_reads types fairness⟩
          · rfl

/-- The occurrences that are judged. -/
def TemporalContext.selected (c : TemporalContext) : List Occurrence :=
  (c.standings.filter (·.2.judged)).map (·.1)

theorem answers_selected {plan m f} : ∀ {as : List Answer}, (∀ a ∈ as, a.Fits plan m f) →
    (as.filterMap (·.judged)).map (·.at_) = ((as.map (·.brief)).filter (·.2.judged)).map (·.1)
  | [], _ => rfl
  | ⟨q, x, .none⟩ :: as, h => by
    have one : x.judged = false := h _ List.mem_cons_self
    have more := answers_selected fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp [Answer.brief, one, more]
  | ⟨q, x, some j⟩ :: as, h => by
    obtain ⟨yes, _, _, _, _, _, _, runs, _⟩ := h _ List.mem_cons_self
    have more := answers_selected fun a ha => h a (List.mem_cons_of_mem _ ha)
    dsimp only at yes runs
    simp [Answer.brief, yes, AskedT.judged, more, runs.place]

/-- **Every property of the source has one standing, in its order, and the judged ones are the selected ones.**
Each has the formula that the source writes, under the fairness that the model sets, and is judged only
without constraints. -/
theorem attachedT {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (h : readT g m = .ok c) :
    ∃ qs, queries plan = .ok qs ∧ c.standings.map (·.1) = qs.map (·.at_) ∧
      c.judged.map (·.at_) = c.selected ∧ (c.judged ≠ [] → fs = []) ∧
      ∀ j ∈ c.judged, ∃ q ∈ qs, (q.at_, .selected j.form.parts) ∈ c.standings ∧
        ∃ env owner state fair, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧
          j.Reads env state q ∧ leftOut plan "fairness" = .ok fair ∧ c.fairness.Reads env state fair := by
  obtain ⟨_, as, all, standings, judged⟩ := readT_parts h
  obtain ⟨read, fits, free⟩ := answers_fits p all
  refine ⟨_, read, by simp [standings, Answer.brief, Function.comp_def], ?_, fun some_ => free ?_, fun j hj => ?_⟩
  · rw [judged, answers_selected fits, TemporalContext.selected, standings]
  · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ some_
    rw [judged] at hj
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    exact ⟨a, ha, by rw [e]; rfl⟩
  · rw [judged] at hj
    obtain ⟨⟨q, x, _⟩, ha, rfl⟩ := List.mem_filterMap.mp hj
    obtain ⟨yes, rest⟩ := fits _ ha
    dsimp only at yes rest
    exact ⟨q, List.mem_map.mpr ⟨_, ha, rfl⟩,
      standings ▸ List.mem_map.mpr ⟨_, ha, by simp [Answer.brief, yes]⟩, rest⟩

/-- No two judged properties have the same place. -/
theorem judged_distinct {g m c} (h : readT g m = .ok c) : (c.judged.map (·.at_)).Nodup := by
  obtain ⟨_, as, all, _⟩ := readT_parts h
  have prepared : ∃ x, prepare g m = .ok x := by
    unfold answers at all
    split at all <;> try contradiction
    exact ⟨_, by assumption⟩
  obtain ⟨⟨plan, fs⟩, p⟩ := prepared
  obtain ⟨qs, read, places, picked, _⟩ := attachedT p h
  rw [picked]
  exact (places ▸ queries_distinct read : (c.standings.map (·.1)).Nodup).sublist (List.filter_sublist.map _)

/-- So a place names one of them. -/
theorem judged_unique {g m c i j} (h : readT g m = .ok c) (hi : i ∈ c.judged) (hj : j ∈ c.judged)
    (same : i.at_ = j.at_) : i = j := by
  have := judged_distinct h
  generalize c.judged = js at *
  induction js with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at this
    rcases List.mem_cons.mp hi with a | a <;> rcases List.mem_cons.mp hj with b | b
    · exact a.trans b.symm
    · exact (this.1 (List.mem_map.mpr ⟨_, b, by rw [← same, a]⟩)).elim
    · exact (this.1 (List.mem_map.mpr ⟨_, a, by rw [same, b]⟩)).elim
    · exact ih a b this.2

/-! ## What the parts of a formula say -/

theorem Form.sat_conjuncts {α} {P : α → V → Prop} {σ n} : ∀ {f : Form α},
    f.Sat P σ n ↔ ∀ p ∈ f.conjuncts, p.Sat P σ n
  | .and p q => by
    rw [Form.conjuncts, List.forall_mem_append, ← sat_conjuncts, ← sat_conjuncts]
    rfl
  | .atom _ | .not _ | .or _ _ | .implies _ _ | .always _ | .eventually _ | .leadsTo _ _ => by
    simp [Form.conjuncts]

/-- A formula about one state has the same answer at the same state. -/
theorem Form.sat_still {α} {P : α → V → Prop} {σ τ n m} (same : σ n = τ m) : ∀ {f : Form α}, f.still = true →
    (f.Sat P σ n ↔ f.Sat P τ m)
  | .atom _, _ => by simp only [Form.Sat, same]
  | .not p, h => not_congr (sat_still same h)
  | .and p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    exact and_congr (sat_still same h.1) (sat_still same h.2)
  | .or p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    exact or_congr (sat_still same h.1) (sat_still same h.2)
  | .implies p q, h => by
    simp only [Form.still, Bool.and_eq_true] at h
    exact imp_congr (sat_still same h.1) (sat_still same h.2)

/-- An initial part is about the first state alone. -/
theorem Form.sat_initial {α} {P : α → V → Prop} {σ τ} {f : Form α} (h : f.part = .initial) (same : σ 0 = τ 0) :
    f.Sat P σ 0 ↔ f.Sat P τ 0 := by
  refine Form.sat_still same ?_
  unfold Form.part at h
  split at h <;> split at h <;> first | assumption | cases h

/-- An invariant part is about each state by itself. -/
theorem Form.sat_invariant {α} {P : α → V → Prop} {σ} {f : Form α} (h : f.part = .invariant) :
    ∃ p : Form α, f = .always p ∧ p.still = true ∧ (f.Sat P σ 0 ↔ ∀ n, p.Sat P σ n) := by
  unfold Form.part at h
  split at h
  · split at h
    · exact ⟨_, rfl, by assumption, by simp [Form.Sat]⟩
    · cases h
  · split at h <;> cases h

/-! ## Behaviors stay among the reachable states -/

theorem Program.Behaves.reached {p : Program} {σ} (h : p.Behaves σ) : ∀ n, Reached p (σ n)
  | 0 => .start h.1
  | n + 1 => by
    rcases h.2 n with same | step
    · rw [same]
      exact h.reached n
    · exact .step (h.reached n) step

/-- Every reachable state has a run to it, which goes on as any run from it does. -/
theorem Reached.behaves {p : Program} {v} (h : Reached p v) : ∀ {τ : Nat → V}, τ 0 = v → p.Runs τ →
    ∃ σ n, p.Behaves σ ∧ ∀ i, σ (n + i) = τ i := by
  induction h with
  | start h => exact fun {τ} e r => ⟨τ, 0, ⟨e ▸ h, r⟩, fun i => by rw [Nat.zero_add]⟩
  | @step v w _ e ih =>
    intro τ t r
    obtain ⟨σ, n, b, same⟩ := @ih (fun | 0 => v | i + 1 => τ i) rfl fun
      | 0 => .inr (show τ 0 ∈ p.edges v from t ▸ e)
      | i + 1 => r i
    exact ⟨σ, n + 1, b, fun i => by rw [Nat.add_assoc, Nat.add_comm 1 i]; exact same (i + 1)⟩

/-- What fairness asks is about the rest of a run, wherever it begins. -/
theorem Fairness.fair_shift {f : Fairness} {σ τ : Nat → V} {n} (same : ∀ i, σ (n + i) = τ i) :
    f.Fair σ ↔ f.Fair τ := by
  have often : ∀ (Q : V → V → Prop), (∀ a, ∃ m, a ≤ m ∧ Q (σ m) (σ (m + 1))) ↔
      ∀ a, ∃ m, a ≤ m ∧ Q (τ m) (τ (m + 1)) := by
    intro Q
    constructor
    · intro h a
      obtain ⟨m, le, q⟩ := h (n + a)
      refine ⟨m - n, by omega, ?_⟩
      rw [← same, ← same, ← Nat.add_assoc, show n + (m - n) = m by omega]
      exact q
    · intro h a
      obtain ⟨m, le, q⟩ := h a
      refine ⟨n + m, by omega, ?_⟩
      rw [Nat.add_assoc, same, same]
      exact q
  have finally_ : ∀ (Q : V → Prop), (∃ a, ∀ m, a ≤ m → Q (σ m)) ↔ ∃ a, ∀ m, a ≤ m → Q (τ m) := by
    intro Q
    constructor
    · rintro ⟨a, h⟩
      exact ⟨a, fun m le => same m ▸ h (n + m) (by omega)⟩
    · rintro ⟨a, h⟩
      refine ⟨n + a, fun m le => ?_⟩
      have := h (m - n) (by omega)
      rwa [← same, show n + (m - n) = m by omega] at this
  refine forall_congr' fun k => imp_congr_right fun _ => ?_
  unfold Fairness.Keeps
  refine or_congr ?_ (often fun v w => f.Takes k v w)
  cases k.strong
  · exact often fun v _ => f.Disabled k v
  · exact finally_ (f.Disabled k)

/-- So a model whose fairness is closed has a fair behavior through every reachable state. -/
theorem TemporalContext.Holds.through {c : TemporalContext} {j} (h : c.Holds j) {v} (r : Reached c.base v) :
    ∃ σ n, c.base.Behaves σ ∧ c.fairness.Fair σ ∧ σ n = v ∧ j.Sat σ := by
  obtain ⟨τ, start, runs, fair⟩ := h.closed v r
  obtain ⟨σ, n, b, same⟩ := r.behaves start runs
  have f := (Fairness.fair_shift same).mpr fair
  exact ⟨σ, n, b, f, by rw [← start, ← same, Nat.add_zero], h.sat σ b f⟩

/-- What holds is not empty: a reachable state is one that some fair behavior satisfies the property on. -/
theorem SafeT.inhabited {g m scope ks} (h : SafeT g m scope ks) :
    ∃ c, BoundT g m scope c ∧ c.base.starts ≠ [] := by
  obtain ⟨c, b, _⟩ := h
  exact ⟨c, b, readC_starts (readS_context (readR_steps (readT_parts b.1).1))⟩

/-- An invariant part that holds is true in every reachable state, not only on fair behaviors. -/
theorem TemporalContext.Holds.invariant {c : TemporalContext} {j} (h : c.Holds j) {f : Form Nat}
    (part : f ∈ j.form.conjuncts) {p : Form Nat} (e : f = .always p) {v} (r : Reached c.base v) :
    ∃ σ n, σ n = v ∧ p.Sat (fun i v => j.truth i v = .ok true) σ n := by
  obtain ⟨σ, n, _, _, at_, sat⟩ := h.through r
  have := Form.sat_conjuncts.mp sat f part
  subst e
  exact ⟨σ, n, at_, this n (Nat.zero_le _)⟩

/-! ## Never both -/

theorem TemporalContext.exclusive {c : TemporalContext} {j σ} (h : c.Holds j) : ¬ c.Refutes j σ :=
  fun r => r.fails (h.sat σ r.behaves r.fair)

/-- No property holds and has a fair behavior that breaks it. -/
theorem exclusiveT {g m scope scope' ks k l} (safe : SafeT g m scope ks) (mem : k ∈ ks) :
    ¬ ViolationT g m scope' k l := by
  rintro ⟨d, hd, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, place', h⟩ := holds k mem
  cases judged_unique hc.1 hi hj (place.trans place'.symm)
  exact TemporalContext.exclusive h bad

/-- A reachable state from which no fair behavior goes on leaves every property without a proof. -/
theorem TemporalContext.unclosed {c : TemporalContext} {v} (r : Reached c.base v) (no : ¬ c.Continues v) :
    ∀ j, ¬ c.Holds j := fun _ h => no (h.closed v r)

/-- So does one where a predicate of the property or an action of the fairness faults. -/
theorem TemporalContext.unanswered {c : TemporalContext} {j v} (r : Reached c.base v) (no : ¬ c.Answers j v) :
    ¬ c.Holds j := fun h => no (h.answers v r)

/-- A property that is not judged neither holds nor fails. -/
theorem unjudged {g m c k} (h : readT g m = .ok c) (no : k ∉ c.selected) :
    (∀ scope ks, k ∈ ks → ¬ SafeT g m scope ks) ∧ ∀ scope l, ¬ ViolationT g m scope k l := by
  have none : ∀ j ∈ c.judged, j.at_ ≠ k := by
    intro j hj e
    obtain ⟨_, as, all, _⟩ := readT_parts h
    have prepared : ∃ x, prepare g m = .ok x := by
      unfold answers at all
      split at all <;> try contradiction
      exact ⟨_, by assumption⟩
    obtain ⟨⟨plan, fs⟩, p⟩ := prepared
    obtain ⟨_, _, _, picked, _⟩ := attachedT p h
    exact no (picked ▸ List.mem_map.mpr ⟨j, hj, e⟩)
  constructor
  · rintro scope ks mem ⟨d, hd, _, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨j, hj, e, _⟩ := holds k mem
    exact none j hj e
  · rintro scope l ⟨d, hd, j, hj, e, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact none j hj e

end F0.V11
