import V11FairRefine

/-!
# Temporal properties with binders and predicates of a step

`V11Temporal` calls two forms of `properties` unsupported that this file reads: a binder (`all x in D { .. }`, `exists`)
and a predicate of a step (`fn(s: State, next: State) { .. }`, or a path to a function of two states) under a temporal
operator.

As in the Rust lowering and engine (`lower.rs`, `validate.rs`, `properties.rs`, `live.rs`):

- a binder is the conjunction, or disjunction, of its body for every value of its domain, in the order of the values;
- a predicate of a step needs `always`, `eventually` or `leads_to` around it. It is judged on a step that changes the
  state. On a step that changes nothing, the engine first pushes every negation to the predicates, and then the
  predicate or its negation holds if the nearest operator is `always` and does not if it is `eventually`. So the
  predicate itself holds there under `always` (`[A]_state`) and not under `eventually` or `leads_to`
  (`<<A>>_state`), and each `!` and each left of `==>` between the operator and the predicate turns that around;
- the fairness and the behaviors are those of `V11Temporal`.

A formula about a step is judged on the history of a behavior: at each place, the state and the one that comes next
(`history`). The stutter is one of the steps of a behavior, so it is one of the pairs.

What stays open, and says so: a model with constraints or a symmetry, a fairness that `V11Temporal` has no meaning for,
a binder over no value, a domain that faults or has no value, `!`, `&&`, `||` or `==>` over a predicate of a step with
no temporal operator between (the engine makes one predicate of the whole), a predicate of a step outside every temporal
operator, the past, deadlines and branching time.

This file is a part of the statement. What checks a certificate is in `V11TwoCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-- A predicate with the values of the binders around it, the last bound first. -/
structure AtomTwo where
  core : Core
  values : List V
  /-- `none`: of one state. `some b`: of a step, and `b` on a step that changes nothing. -/
  still : Option Bool

/-- A predicate that a path names, of the state or of the step, and whether it is of the step. -/
def namedTwo (env : Env) (state : Nat) (p : Path) (s : Span) : M (Core × Bool) := do
  let some (o, name) := pathTo p | no "predicate path" s
  let some (i, f) := callable env.funcs o name | throw (.name name)
  unless f.typeParams.isEmpty do no "predicate of a state or a step" s
  let types := (← parameters (scopeOf env ⟨o, f⟩) ⟨o, f⟩).map (·.2)
  unless types.all (sameTy depth · (.data state)) do no "predicate of a state or a step" s
  match ← result env o f, types.length with
  | .bool, 1 => pure (.call i [.var 0], false)
  | .bool, 2 => pure (.call i [.var 1, .var 0], true)
  | _, _ => no "predicate of a state or a step" s

/-- A predicate written in place, with the names of the binders around it as its other locals. The last state that it
takes is local 0. -/
def closureTwo (env : Env) (state : Nat) (ls : Locals) (xs : List (Ident × Option TypeExpr)) (ret : Option TypeExpr)
    (body : Expr) (s : Span) : M (Core × Bool) := do
  for (_, t) in xs do
    if let some t := t then
      unless sameTy depth (← typeOf env depth t) (.data state) do no "predicate of a state or a step" s
  if let some r := ret then
    unless sameTy depth (← typeOf env depth r) .bool do no "predicate of a state or a step" s
  let step ← match xs.length with
    | 1 => pure false
    | 2 => pure true
    | _ => no "predicate of a state or a step" s
  let inner := xs.foldl (fun ls x => (x.1.text, Ty.data state) :: ls) ls
  pure (← (elaborator elabFuel env).check inner .bool body, step)

/-- A new atom at the end. A predicate of a step takes its answer on a stutter from the operator around it. -/
def addAtom (atoms : List AtomTwo) (values : List V) (under : Option Bool) (s : Span) :
    Core × Bool → M (Form Nat × List AtomTwo)
  | (core, false) => pure (.atom atoms.length, atoms ++ [⟨core, values, none⟩])
  | (core, true) => match under with
    | some b => pure (.atom atoms.length, atoms ++ [⟨core, values, some b⟩])
    | none => no "a predicate of a step outside a temporal operator" s

/-- A formula as the source writes it. `ls` are the locals of the binders around it and `values` their values, and
`under` is the answer of a predicate of a step on a stutter here: by the nearest temporal operator, turned around by
each negation since. -/
def phraseTwo (env : Env) (defs : Defs) (state : Nat) : Nat → Nat → String → Locals → List V → Option Bool →
    List AtomTwo → Expr → M (Form Nat × List AtomTwo)
  | 0, _, _, _, _, _, _, _ => .error .fuel
  | n + 1, d, owner, ls, values, under, atoms, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    let read := fun (under : Option Bool) (atoms : List AtomTwo) (e : Expr) =>
      phraseTwo env defs state n d owner ls values under atoms e
    -- Without a temporal operator in it the engine makes one predicate of the whole, and `!` or `==>` of a predicate
    -- of a step is then another predicate than that of its parts. The formula that was read says whether it has one,
    -- after every name in it was looked up.
    let joined := fun (r : Form Nat × List AtomTwo) =>
      if r.1.still && (r.2.drop atoms.length).any (·.still.isSome) then
        no "a Boolean operator over a predicate of a step" s
      else pure r
    let one := fun (f : Form Nat → Form Nat) (under : Option Bool) (e : Expr) => do
      let (p, atoms) ← read under atoms e
      pure (f p, atoms)
    let two := fun (f : Form Nat → Form Nat → Form Nat) (under : Option Bool) (a b : Expr) => do
      let (p, atoms) ← read under atoms a
      let (q, atoms) ← read under atoms b
      pure (f p q, atoms)
    let closure := fun (xs : List (Ident × Option TypeExpr)) (ret : Option TypeExpr) (body : Expr) => do
      addAtom atoms values under s (← closureTwo { env with owner } state ls xs ret body s)
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => phraseTwo env defs state n (d + 1) o (hidden ls) values under atoms e
      | none => do addAtom atoms values under s (← namedTwo env state p s)
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es with
      | [f], [e] =>
        if f.text == "always" then one .always (some true) e else
        if f.text == "eventually" then one .eventually (some false) e else no "temporal operator" s
      | [f], [a, b] => if f.text == "leads_to" then two .leadsTo (some false) a b else no "temporal operator" s
      | fs, [] =>
        if fs.any (otherOperators.contains ·.text) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => phraseTwo env defs state n (d + 1) o (hidden ls) values under atoms e
        | none => no "temporal formula" s
      | _, _ => no "temporal operator" s
    | .unary .not e => do joined (← one .not (under.map (!·)) e)
    | .binary .and a b => do joined (← two .and under a b)
    | .binary .or a b => do joined (← two .or under a b)
    | .binary .implies a b => do
      let (p, atoms) ← read (under.map (!·)) atoms a
      let (q, atoms) ← read under atoms b
      joined (.implies p q, atoms)
    | .block (.mk [] e _) => read under atoms e
    | .quant q bs (.mk [] body _) => do
      let join ← match q with
        | .all => pure Form.and
        | .exists_ => pure Form.or
        | _ => no "temporal formula" s
      let (_, domains, inner) ← domainsOf { env with owner } ls bs
      let t ← link env (domains.flatMap (coreCalls budget))
      let choices ← match expand { t with defs } domains values with
        | .ok c => pure c
        | _ => no "a domain without a value" s
      let (parts, atoms) ← choices.foldlM (fun (parts, atoms) chosen => do
        let (p, atoms) ← phraseTwo env defs state n d owner inner chosen under atoms body
        pure (parts ++ [p], atoms)) (([] : List (Form Nat)), atoms)
      match parts with
      | [] => no "a binder over no value" s
      | p :: rest => pure (rest.foldl join p, atoms)
    | .closure [.mk x t _] body => closure [(x, some t)] none body
    | .closure [.mk x t _, .mk y u _] body => closure [(x, some t), (y, some u)] none body
    | .lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body => closure [(x, t)] ret body
    | .lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _, .mk (.mk (.path ⟨[y], _⟩) _) u _] ret body =>
      closure [(x, t), (y, u)] ret body
    | _ => no "temporal formula" s

/-- One entry of `properties`, as `property` reads it. -/
def propertyTwo (env : Env) (defs : Defs) (state : Nat) : Expr → M (Form Nat × List AtomTwo)
  | .mk (.path p) s => match formulaAt env "Temporal" p with
    | some (o, e) => phraseTwo env defs state elabFuel 0 o [] [] none [] e
    | none => no "a function to Temporal" s
  | e => phraseTwo env defs state elabFuel 0 "" [] [] none [] e

/-- A property that is judged here, with its predicates on a table of its own. The atoms of the formula are places in
`atoms`. -/
structure JudgedTwo where
  at_ : Occurrence
  table : Prog
  atoms : List AtomTwo
  form : Form Nat

def judgedOfTwo (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedTwo := do
  let (f, atoms) ← propertyTwo env defs state q.written
  let t ← link env (atoms.flatMap fun a => coreCalls budget a.core)
  pure ⟨q.at_, { t with defs }, atoms, f⟩

/-- Has `V11Temporal` no meaning for the property itself? -/
def Answer.unread (a : Answer) : Bool := match a.asked with
  | .unsupported _ => true
  | _ => false

/-- Read only properties left unsupported by the supplied temporal reading. An unread fairness,
a constraint or a symmetry is a different standing and never qualifies. -/
def pairingFrom (g : Graph) (m : String) (as : List Answer) : Except Refusal (List JudgedTwo) :=
  let open_ := as.filter (·.unread)
  if open_.isEmpty then .ok [] else
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (plan, _) => match scene plan m with
    | .gap w => .error (.gap w)
    | .stop w => .error (.stop w)
    | .ok (env, defs, owner) => match declAt env owner with
      | .none => .error (.gap (.name owner))
      | some state => .ok (open_.filterMap fun a => (judgedOfTwo env defs state a.query).toOption)

/-- The properties that are read here, in source order: those of the ones that `answers` calls unsupported that have a
meaning here. So a model with constraints, a symmetry or a fairness without a meaning has none. -/
def pairing (g : Graph) (m : String) : Except Refusal (List JudgedTwo) :=
  match answers g m with
  | .error e => .error e
  | .ok (_, as) => pairingFrom g m as

structure TwoContext where
  /-- What `readT` gives. It alone decides the states, the steps, the refinements, the fairness and the other
  properties. -/
  temporal : TemporalContext
  /-- The properties that are judged here, in source order. -/
  judged : List JudgedTwo

def readTwo (g : Graph) (m : String) : Except Refusal TwoContext :=
  match readT g m with
  | .error e => .error e
  | .ok c => match pairing g m with
    | .error e => .error e
    | .ok js => .ok ⟨c, js⟩

abbrev TwoContext.base (c : TwoContext) : Program := c.temporal.base
abbrev TwoContext.fairness (c : TwoContext) : Fairness := c.temporal.fairness

/-! ## Behaviors -/

/-- The history of a behavior: at each place, the state and the next one. -/
def history (σ : Nat → V) (n : Nat) : V := .list [σ n, σ (n + 1)]

def AtomTwo.value (a : AtomTwo) (t : Prog) (env : List V) : Res Bool :=
  match eval t budget (env ++ a.values) a.core with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .fault
  | .gap g => .gap g

/-- The predicate on the step from `v` to `w`. -/
def AtomTwo.truth (a : AtomTwo) (t : Prog) (v w : V) : Res Bool :=
  match a.still with
  | none => a.value t [v]
  | some b => if w.same v then .ok b else a.value t [w, v]

/-- Atom `i` at a place of a history. -/
def JudgedTwo.truth (j : JudgedTwo) (i : Nat) (h : V) : Res Bool :=
  match h with
  | .list [v, w] => match nth j.atoms i with
    | some a => a.truth j.table v w
    | none => .gap (.frame "atom")
  | _ => .gap (.frame "history")

/-- The property holds of a behavior. -/
def JudgedTwo.Sat (j : JudgedTwo) (σ : Nat → V) : Prop :=
  j.form.Sat (fun i h => j.truth i h = .ok true) (history σ) 0

/-- Every predicate has a value on every step of a behavior from `v`, the stutter too, and every action of the
fairness has one at `v`. -/
structure TwoContext.Answers (c : TwoContext) (j : JudgedTwo) (v : V) : Prop where
  atoms : ∀ w, c.base.Moves v w → ∀ i ∈ j.form.atoms, ∃ b, j.truth i (.list [v, w]) = .ok b
  actions : ∀ k ∈ c.fairness.clauses, ∃ ws, c.fairness.changes k v = .ok ws

/-- The property holds. A fair behavior goes on from every reachable state, as `TemporalContext.Holds` asks. -/
structure TwoContext.Holds (c : TwoContext) (j : JudgedTwo) : Prop where
  answers : ∀ v, Reached c.base v → c.Answers j v
  closed : ∀ v, Reached c.base v → c.temporal.Continues v
  sat : ∀ σ, c.base.Behaves σ → c.fairness.Fair σ → j.Sat σ

/-- The behavior `σ` is fair and does not satisfy the property, and nothing else fails on it. -/
structure TwoContext.Refutes (c : TwoContext) (j : JudgedTwo) (σ : Nat → V) : Prop where
  behaves : c.base.Behaves σ
  clean : ∀ n, c.base.diagnostic (σ n) = .ok none
  opens : c.temporal.refined.opens (σ 0) = .ok none
  quiet : ∀ n, c.temporal.refined.steps.judge ⟨σ n, σ (n + 1)⟩ = .ok none
  refines : ∀ n, c.temporal.refined.moves ⟨σ n, σ (n + 1)⟩ = .ok none
  answers : ∀ n, c.Answers j (σ n)
  fair : c.fairness.Fair σ
  fails : ¬ j.Sat σ

/-! ## The certified statements -/

def BoundTwo (g : Graph) (m : String) (scope : Coverage) (c : TwoContext) : Prop :=
  readTwo g m = .ok c ∧ c.base.scope = scope

/-- `SafeT` for the properties `ks`, and each property in `ps`, which is judged here, holds too. -/
def SafeTwo (g : Graph) (m : String) (scope : Coverage) (ks ps : List Occurrence) : Prop :=
  SafeT g m scope ks ∧ ∃ c, BoundTwo g m scope c ∧ ∀ k ∈ ps, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The property at `k` fails on the behavior of a lasso. -/
def ViolationTwo (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, BoundTwo g m scope c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run

theorem readTwo_parts {g m c} (h : readTwo g m = .ok c) :
    readT g m = .ok c.temporal ∧ pairing g m = .ok c.judged := by
  unfold readTwo at h
  split at h <;> try contradiction
  rename_i t read
  split at h <;> try contradiction
  rename_i js all
  cases h
  exact ⟨read, all⟩

theorem pairingFrom_reads {g m js as} (h : pairingFrom g m as = .ok js) :
    ∀ j ∈ js, ∃ a ∈ as, a.unread = true ∧ ∃ env defs state, judgedOfTwo env defs state a.query = .ok j := by
  dsimp only [pairingFrom] at h
  split at h
  · cases h
    intro j hj
    cases hj
  · split at h <;> try contradiction
    rename_i plan _ _
    split at h <;> try contradiction
    rename_i env defs owner _
    split at h <;> try contradiction
    rename_i state _
    cases h
    intro j hj
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    obtain ⟨mem, open_⟩ := List.mem_filter.mp ha
    refine ⟨a, mem, open_, env, defs, state, ?_⟩
    cases r : judgedOfTwo env defs state a.query with
    | error w => rw [r] at e; cases e
    | ok x => rw [r] at e; cases e; rfl

/-- **What is judged here had no meaning before**, and each is read from its own entry of `properties`. -/
theorem pairing_reads {g m js as f} (all : answers g m = .ok (f, as)) (h : pairing g m = .ok js) :
    ∀ j ∈ js, ∃ a ∈ as, a.unread = true ∧ ∃ env defs state, judgedOfTwo env defs state a.query = .ok j := by
  apply pairingFrom_reads (g := g) (m := m)
  simpa only [pairing, all] using h

end F0.V11
