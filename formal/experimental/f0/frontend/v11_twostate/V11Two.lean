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
