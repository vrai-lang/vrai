import V11Temporal

/-!
# Properties of the past, and deadlines

`V11Temporal` leaves two shapes of `properties` open, and this file reads them beside it:

- `always(p)`, where `p` is made of predicates of one state, the Boolean operators and `once`, `historically`,
  `since`, `prev_distinct`, `previously` and `weak_previously`;
- `within(k) { leads_to(p, q) }`, where `p` and `q` are about one state and `k` is the literal of the source.

As in the Rust lowering and engine (`lower.rs`, `past.rs`, `branch.rs`) and in `TypedTLA` (`Past`, `Bounded`):

- the past of a place is every earlier place of the same behavior, and the place itself. Two behaviors that meet in
  one state keep their own pasts;
- `prev_distinct(p)` asks `p` of the last state that was another one. A step that leaves the state as it is, also one
  that `next` gives, does not make a previous state. Without an earlier other state it is false;
- `previously(p)` and `weak_previously(p)` ask `p` of the place before, also if a stutter came from there. At the first
  place there is none, and then `previously` is false and `weak_previously` is true. So the two differ only there, and a
  stutter can change either of them;
- a deadline counts the steps that change the state. A stutter costs nothing;
- a deadline is about the behaviors that go on: they change the state again and again, or are again and again where
  no step changes it. So waiting forever breaks no deadline, and a dead end before the goal breaks every one.

Only what the older reader calls unsupported is read here, in a model with no constraint, no symmetry and no clause
of fairness. The rest keeps the answer that it had: every operator of branching time, and every other use of `within`.

This file is a part of the statement. What checks a certificate is in `V11PastCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Formulas -/

/-- A formula about a state and what came before it. -/
inductive Past (α : Type) where
  | atom (a : α)
  | not (p : Past α)
  | and (p q : Past α)
  | or (p q : Past α)
  | implies (p q : Past α)
  | once (p : Past α)
  | historically (p : Past α)
  /-- `since(p, q)`: `q` was true at some place, and `p` at every later one up to here. -/
  | since (p q : Past α)
  | prevDistinct (p : Past α)
  /-- `p` was true at the place before, and there is one. -/
  | previously (p : Past α)
  /-- `p` was true at the place before, if there is one. -/
  | weakPreviously (p : Past α)
  deriving DecidableEq, Repr

/-- Does the formula hold at the place `n` of the behavior `σ`? -/
def Past.Sat {α} (P : α → V → Prop) (σ : Nat → V) : Past α → Nat → Prop
  | .atom a, n => P a (σ n)
  | .not p, n => ¬ p.Sat P σ n
  | .and p q, n => p.Sat P σ n ∧ q.Sat P σ n
  | .or p q, n => p.Sat P σ n ∨ q.Sat P σ n
  | .implies p q, n => p.Sat P σ n → q.Sat P σ n
  | .once p, n => ∃ m, m ≤ n ∧ p.Sat P σ m
  | .historically p, n => ∀ m, m ≤ n → p.Sat P σ m
  | .since p q, n => ∃ m, m ≤ n ∧ q.Sat P σ m ∧ ∀ i, m < i → i ≤ n → p.Sat P σ i
  | .prevDistinct p, n => ∃ m, m < n ∧ σ m ≠ σ n ∧ (∀ i, m < i → i ≤ n → σ i = σ n) ∧ p.Sat P σ m
  | .previously p, n => ∃ m, m + 1 = n ∧ p.Sat P σ m
  | .weakPreviously p, n => ∀ m, m + 1 = n → p.Sat P σ m

def Past.atoms {α} : Past α → List α
  | .atom a => [a]
  | .not p | .once p | .historically p | .prevDistinct p | .previously p | .weakPreviously p => p.atoms
  | .and p q | .or p q | .implies p q | .since p q => p.atoms ++ q.atoms

/-- How many of the `i` steps from the place `n` on change the state. -/
def changed (σ : Nat → V) (n : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => changed σ n i + if (σ (n + i)).same (σ (n + i + 1)) then 0 else 1

/-- A property that is read here. -/
inductive Timed (α : Type) where
  /-- `always(p)`. -/
  | always (p : Past α)
  /-- `within(k) { leads_to(p, q) }`. -/
  | within (k : Nat) (p q : Form α)
  deriving DecidableEq, Repr

/-- Does the property hold of the behavior `σ`? A deadline runs from each place where `p` is true. -/
def Timed.Sat {α} (P : α → V → Prop) (σ : Nat → V) : Timed α → Prop
  | .always p => ∀ n, p.Sat P σ n
  | .within k p q => ∀ n, p.Sat P σ n → ∃ i, changed σ n i ≤ k ∧ q.Sat P σ (n + i)

def Timed.atoms {α} : Timed α → List α
  | .always p => p.atoms
  | .within _ p q => p.atoms ++ q.atoms

/-- What a property asks, as a claim lists it. The number is that of the source. -/
inductive Kind where
  | past
  | within (k : Nat)
  deriving DecidableEq, Repr

def Timed.kind {α} : Timed α → Kind
  | .always _ => .past
  | .within k _ _ => .within k

/-! ## Reading the source -/

/-- A formula of the past as the source writes it. Atoms, named formulas and `extra` are as in `formula`. -/
def pastFormula (env : Env) (state : Nat) : Nat → Nat → String → List Callable → Expr → M (Past Nat × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, owner, extra, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    let one := fun (f : Past Nat → Past Nat) (e : Expr) => do
      let (p, extra) ← pastFormula env state n d owner extra e
      pure (f p, extra)
    let two := fun (f : Past Nat → Past Nat → Past Nat) (a b : Expr) => do
      let (p, extra) ← pastFormula env state n d owner extra a
      let (q, extra) ← pastFormula env state n d owner extra b
      pure (f p q, extra)
    let inline := fun (x : Ident) (t ret : Option TypeExpr) (body : Expr) => do
      let f ← inlined env state owner x t ret body s
      pure (Past.atom (env.funcs.length + extra.length), extra ++ [f])
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => pastFormula env state n (d + 1) o extra e
      | none => do pure (.atom (← predicateAt env state p s), extra)
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es with
      | [f], [e] =>
        if f.text == "once" then one .once e else
        if f.text == "historically" then one .historically e else
        if f.text == "prev_distinct" then one .prevDistinct e else
        if f.text == "previously" then one .previously e else
        if f.text == "weak_previously" then one .weakPreviously e else no "temporal operator" s
      | [f], [a, b] => if f.text == "since" then two .since a b else no "temporal operator" s
      | fs, [] =>
        if fs.any (otherOperators.contains ·.text) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => pastFormula env state n (d + 1) o extra e
        | none => no "temporal formula" s
      | _, _ => no "temporal operator" s
    | .unary .not e => one .not e
    | .binary .and a b => two .and a b
    | .binary .or a b => two .or a b
    | .binary .implies a b => two .implies a b
    | .block (.mk [] e _) => one id e
    | .closure [.mk x t _] body => inline x (some t) none body
    | .lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body => inline x t ret body
    | _ => no "temporal formula" s

/-- A whole property. `k` is the bound of the nearest `within` around it. -/
def timed (env : Env) (state : Nat) : Nat → Nat → Option Nat → String → Expr → M (Timed Nat × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, k, owner, .mk x s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    match x with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => timed env state n (d + 1) k o e
      | none => no "temporal formula" s
    | .block (.mk [] e _) => timed env state n d k owner e
    | .within i (.mk [] e _) => timed env state n d (some i) owner e
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es, k with
      | [f], [e], none =>
        if f.text == "always" then always (← pastFormula env state n d owner [] e) else no "temporal operator" s
      | [f], [a, b], some k =>
        if f.text == "leads_to" then deadline k (formula env state n d owner) a b s else no "temporal operator" s
      | fs, [], _ =>
        if fs.any (otherOperators.contains ·.text) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => timed env state n (d + 1) k o e
        | none => no "temporal formula" s
      | _, _, _ => no "temporal operator" s
    | _ => no "temporal formula" s
where
  always (x : Past Nat × List Callable) : M (Timed Nat × List Callable) := pure (.always x.1, x.2)
  /-- Both sides are read by the older reader, and each must be about one state. -/
  deadline (k : Nat) (read : List Callable → Expr → M (Form Nat × List Callable)) (a b : Expr) (s : Span) :
      M (Timed Nat × List Callable) := do
    let (p, extra) ← read [] a
    let (q, extra) ← read extra b
    unless p.still && q.still do no "a deadline of one state" s
    pure (.within k p q, extra)

/-- One entry of `properties`, as in `property`. -/
def timedProperty (env : Env) (state : Nat) : Expr → M (Timed Nat × List Callable)
  | .mk (.path p) s => match formulaAt env "Temporal" p with
    | some (o, e) => timed env state elabFuel 0 none o e
    | none => no "a function to Temporal" s
  | e => timed env state elabFuel 0 none "" e

/-- A property that is judged here, with a table of its own as in `JudgedT`. -/
structure JudgedP where
  at_ : Occurrence
  table : Prog
  form : Timed Nat

def JudgedP.brief (j : JudgedP) : Occurrence × Kind := (j.at_, j.form.kind)

def judgedOfP (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedP := do
  let (f, extra) ← timedProperty env state q.written
  let t ← link { env with funcs := env.funcs ++ extra } (f.atoms.map (false, ·))
  pure ⟨q.at_, { t with defs }, f⟩

def AskedT.unread : AskedT → Bool
  | .unsupported _ => true
  | _ => false

/-- What the older reader has no meaning for is read again. Everything else keeps its answer. -/
def again (env : Env) (defs : Defs) (state : Nat) (a : Answer) : Option JudgedP :=
  if a.asked.unread then
    match judgedOfP env defs state a.query with
    | .ok j => some j
    | .error _ => none
  else none

/-- The properties that are judged here, in source order. `answers` stays the one reader of the setting: it says which
properties there are, and gives none as unsupported under a constraint, a symmetry or a fairness without a meaning. -/
def timely (g : Graph) (m : String) : Except Refusal (List JudgedP) :=
  match answers g m, prepare g m with
  | .error e, _ => .error e
  | _, .error e => .error (.admission e)
  | .ok (f, as), .ok (plan, _) =>
    if f.clauses.isEmpty && as.any (·.asked.unread) then
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | none => .error (.gap (.name owner))
        | some state => .ok (as.filterMap (again env defs state))
    else .ok []

structure PastContext where
  /-- What `readT` gives. It alone decides the states, the steps, the refinements and every property that it reads. -/
  older : TemporalContext
  /-- The properties that are judged here, in source order. -/
  judged : List JudgedP

/-- The entry point for a model whose properties of the past and deadlines are judged. -/
def readP (g : Graph) (m : String) : Except Refusal PastContext :=
  match readT g m with
  | .error e => .error e
  | .ok c => match timely g m with
    | .error e => .error e
    | .ok js => .ok ⟨c, js⟩

/-! ## What holds, and what fails -/

/-- The run goes on: again and again it changes the state, or is where no step changes it. -/
def Program.Progresses (p : Program) (σ : Nat → V) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (σ (m + 1) ≠ σ m ∨ ∀ w ∈ p.edges (σ m), w = σ m)

/-- The behaviors that a property is about: all of them, and for a deadline those that go on. -/
def Timed.About {α} (p : Program) (σ : Nat → V) : Timed α → Prop
  | .always _ => True
  | .within .. => p.Progresses σ

/-- The value of an atom, by the evaluator of `JudgedT`. -/
def JudgedP.truth (j : JudgedP) (i : Nat) (v : V) : Res Bool := JudgedT.truth ⟨j.at_, j.table, .atom i⟩ i v

def JudgedP.Sat (j : JudgedP) (σ : Nat → V) : Prop := j.form.Sat (fun i v => j.truth i v = .ok true) σ

/-- Every predicate of the property has a meaning at `v`, without a fault. None is skipped, whatever another one says. -/
def JudgedP.Answers (j : JudgedP) (v : V) : Prop := ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b

abbrev PastContext.base (c : PastContext) : Program := c.older.base

/-- The property holds of every behavior that it is about. -/
structure PastContext.Holds (c : PastContext) (j : JudgedP) : Prop where
  answers : ∀ v, Reached c.base v → j.Answers v
  sat : ∀ σ, c.base.Behaves σ → j.form.About c.base σ → j.Sat σ

/-- The behavior `σ` is one that the property is about, and does not satisfy it. Nothing else fails on it, as in
`TemporalContext.Refutes`. -/
structure PastContext.Refutes (c : PastContext) (j : JudgedP) (σ : Nat → V) : Prop where
  behaves : c.base.Behaves σ
  clean : ∀ n, c.base.diagnostic (σ n) = .ok none
  opens : c.older.refined.opens (σ 0) = .ok none
  quiet : ∀ n, c.older.refined.steps.judge ⟨σ n, σ (n + 1)⟩ = .ok none
  refines : ∀ n, c.older.refined.moves ⟨σ n, σ (n + 1)⟩ = .ok none
  answers : ∀ n, j.Answers (σ n)
  about : j.form.About c.base σ
  fails : ¬ j.Sat σ

def BoundP (g : Graph) (m : String) (scope : Coverage) (c : PastContext) : Prop :=
  readP g m = .ok c ∧ c.base.scope = scope

/-- `SafeT` with the properties `ks` that it judges, and each property in `ps` holds. -/
def SafeP (g : Graph) (m : String) (scope : Coverage) (ks ps : List Occurrence) : Prop :=
  ∃ c, BoundP g m scope c ∧ SafeT g m scope ks ∧ ∀ k ∈ ps, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The property at `k` fails on the behavior of a lasso. -/
def ViolationP (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, BoundP g m scope c ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Refutes j l.run

/-! ## The older semantics is unchanged -/

theorem readP_parts {g m c} (h : readP g m = .ok c) : readT g m = .ok c.older ∧ timely g m = .ok c.judged := by
  unfold readP at h
  split at h <;> try contradiction
  rename_i t read
  split at h <;> try contradiction
  rename_i js all
  cases h
  exact ⟨read, all⟩

theorem boundT_of_boundP {g m scope c} (h : BoundP g m scope c) : BoundT g m scope c.older :=
  ⟨(readP_parts h.1).1, h.2⟩

/-- **Projection.** Judging more properties never makes a model safe that was not, or an older property true. -/
theorem safeT_of_safeP {g m scope ks ps} : SafeP g m scope ks ps → SafeT g m scope ks
  | ⟨_, _, safe, _⟩ => safe

/-- With no property judged here it says what `SafeT` says. -/
theorem safeP_nil {g m scope c ks} (bound : BoundP g m scope c) : SafeP g m scope ks [] ↔ SafeT g m scope ks :=
  ⟨safeT_of_safeP, fun s => ⟨c, bound, s, by simp⟩⟩

/-! ## Each property is the one that the source writes -/

/-- `j` runs what `q` says, read against `env`. -/
structure JudgedP.Reads (j : JudgedP) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  form : ∃ extra, timedProperty env state q.written = .ok (j.form, extra) ∧ ∃ defs linked, defsOf env = .ok defs ∧
    link { env with funcs := env.funcs ++ extra } (j.form.atoms.map (false, ·)) = .ok linked ∧
    j.table = { linked with defs }

theorem judgedOfP_reads {env defs state q j} (types : defsOf env = .ok defs)
    (h : judgedOfP env defs state q = .ok j) : j.Reads env state q := by
  simp only [judgedOfP, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i x read
  obtain ⟨f, extra⟩ := x
  dsimp only at h
  split at h <;> try contradiction
  rename_i t linked
  cases h
  exact ⟨rfl, extra, read, defs, t, types, linked, rfl⟩

theorem again_some {env defs state a j} (h : again env defs state a = some j) :
    a.asked.unread = true ∧ judgedOfP env defs state a.query = .ok j := by
  unfold again at h
  split at h
  · split at h <;> cases h
    exact ⟨by assumption, by assumption⟩
  · cases h

/-- **Each property that is judged here is one that the older reader left without a meaning**, and it is read as the
source writes it, in a model without a clause of fairness. -/
theorem timely_reads {g m plan fs f as js} (p : prepare g m = .ok (plan, fs)) (asks : answers g m = .ok (f, as))
    (h : timely g m = .ok js) : (js ≠ [] → f.clauses = []) ∧ ∀ j ∈ js, ∃ a ∈ as, a.asked.unread = true ∧
      ∃ env owner state, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧
        j.Reads env state a.query := by
  unfold timely at h
  rw [asks, p] at h
  dsimp only at h
  split at h
  · rename_i free
    split at h <;> try contradiction
    rename_i env defs owner s
    obtain ⟨reads, types⟩ := scene_reads s
    split at h <;> try contradiction
    rename_i state place
    cases h
    refine ⟨fun _ => List.isEmpty_iff.mp (Bool.and_eq_true _ _ |>.mp free).1, fun j hj => ?_⟩
    obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp hj
    obtain ⟨open_, read⟩ := again_some e
    exact ⟨a, ha, open_, env, owner, state, reads, place, judgedOfP_reads types read⟩
  · cases h
    simp

theorem filterMap_places {f : Answer → Option JudgedP} (h : ∀ a j, f a = some j → j.at_ = a.query.at_) :
    ∀ as : List Answer, ((as.filterMap f).map (·.at_)).Sublist (as.map (·.query.at_))
  | [] => .slnil
  | a :: as => by
    cases e : f a with
    | none =>
      rw [List.filterMap_cons_none e]
      exact .cons _ (filterMap_places h as)
    | some j =>
      rw [List.filterMap_cons_some e, List.map_cons, List.map_cons, h a j e]
      exact .cons_cons _ (filterMap_places h as)

/-- Their places are places of the setting, in its order. -/
theorem timely_places {g m f as js} (asks : answers g m = .ok (f, as)) (h : timely g m = .ok js) :
    (js.map (·.at_)).Sublist (as.map (·.query.at_)) := by
  unfold timely at h
  rw [asks] at h
  split at h <;> try contradiction
  rename_i same _
  cases same
  split at h
  · split at h <;> try contradiction
    rename_i env defs owner s
    split at h <;> try contradiction
    cases h
    refine filterMap_places (fun a j e => ?_) as
    exact (judgedOfP_reads (scene_reads s).2 (again_some e).2).place
  · cases h
    exact List.nil_sublist _

/-- No two of them have the same place. -/
theorem timely_distinct {g m js} (h : timely g m = .ok js) : (js.map (·.at_)).Nodup := by
  have read := h
  unfold timely at read
  split at read <;> try contradiction
  rename_i f as plan fs asks p
  refine List.Nodup.sublist (timely_places asks h) ?_
  have := queries_distinct (answers_fits p asks).1
  rwa [List.map_map] at this

/-- So a place names one of them. -/
theorem timely_unique {js : List JudgedP} (h : (js.map (·.at_)).Nodup) {i j} (hi : i ∈ js) (hj : j ∈ js)
    (same : i.at_ = j.at_) : i = j := by
  induction js with
  | nil => cases hi
  | cons x xs ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hi with a | a <;> rcases List.mem_cons.mp hj with b | b
    · exact a.trans b.symm
    · exact (h.1 (List.mem_map.mpr ⟨_, b, by rw [← same, a]⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_, a, by rw [same, b]⟩)).elim
    · exact ih h.2 a b

/-! ## Never both -/

theorem PastContext.exclusive {c : PastContext} {j σ} (h : c.Holds j) : ¬ c.Refutes j σ :=
  fun r => r.fails (h.sat σ r.behaves r.about)

/-- No property holds and has a behavior that breaks it. -/
theorem exclusiveP {g m scope scope' ks ps k l} (safe : SafeP g m scope ks ps) (mem : k ∈ ps) :
    ¬ ViolationP g m scope' k l := by
  rintro ⟨d, hd, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, place', h⟩ := holds k mem
  cases timely_unique (timely_distinct (readP_parts hc.1).2) hi hj (place.trans place'.symm)
  exact PastContext.exclusive h bad

/-- A property that is not judged here neither holds nor fails here. -/
theorem untimely {g m c k} (h : readP g m = .ok c) (none : ∀ j ∈ c.judged, j.at_ ≠ k) :
    (∀ scope ks ps, k ∈ ps → ¬ SafeP g m scope ks ps) ∧ ∀ scope l, ¬ ViolationP g m scope k l := by
  constructor
  · rintro scope ks ps mem ⟨d, hd, _, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨j, hj, e, _⟩ := holds k mem
    exact none j hj e
  · rintro scope l ⟨d, hd, j, hj, e, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact none j hj e

/-- One reachable state where a predicate faults leaves the property without a proof, also if a guard hides it. -/
theorem PastContext.unanswered {c : PastContext} {j v} (r : Reached c.base v) (no : ¬ j.Answers v) : ¬ c.Holds j :=
  fun h => no (h.answers v r)

/-! ## What the operators say of a stutter -/

theorem same_self (v : V) : v.same v = true := same_iff.mpr rfl

/-- **A stutter makes no previous state.** -/
theorem Past.prevDistinct_stutter {α} {P : α → V → Prop} {σ n} {p : Past α} (h : σ (n + 1) = σ n) :
    (Past.prevDistinct p).Sat P σ (n + 1) ↔ (Past.prevDistinct p).Sat P σ n := by
  constructor
  · rintro ⟨m, lt, ne, run, sat⟩
    have : m ≠ n := fun e => ne (by rw [e, h])
    exact ⟨m, by omega, h ▸ ne, fun i a b => h ▸ run i a (by omega), sat⟩
  · rintro ⟨m, lt, ne, run, sat⟩
    refine ⟨m, by omega, h ▸ ne, fun i a b => ?_, sat⟩
    by_cases e : i = n + 1
    · rw [e]
    · rw [h]
      exact run i a (by omega)

/-- **At the first place `previously` is false and `weak_previously` is true**, whatever they ask. -/
theorem Past.previously_first {α} {P : α → V → Prop} {σ} {p : Past α} :
    ¬ (Past.previously p).Sat P σ 0 ∧ (Past.weakPreviously p).Sat P σ 0 :=
  ⟨fun ⟨m, e, _⟩ => by omega, fun m e => by omega⟩

/-- **At every later place both ask the place before**, also after a stutter. -/
theorem Past.previously_later {α} {P : α → V → Prop} {σ n} {p : Past α} :
    ((Past.previously p).Sat P σ (n + 1) ↔ p.Sat P σ n) ∧ ((Past.weakPreviously p).Sat P σ (n + 1) ↔ p.Sat P σ n) :=
  ⟨⟨fun ⟨_, e, h⟩ => Nat.succ.inj e ▸ h, fun h => ⟨n, rfl, h⟩⟩, fun h => h n rfl, fun h _ e => Nat.succ.inj e ▸ h⟩

/-- **A stutter can change what `previously` says**, unlike `prev_distinct`: here the state is the same at both places. -/
theorem Past.previously_stutters {α} {P : α → V → Prop} {σ} {p : Past α} (h : p.Sat P σ 0) :
    ¬ (Past.previously p).Sat P σ 0 ∧ (Past.previously p).Sat P σ 1 :=
  ⟨Past.previously_first.1, Past.previously_later.1.mpr h⟩

/-- **A stutter costs a deadline nothing**, and a change costs one. -/
theorem changed_stutter {σ n i} (h : σ (n + i + 1) = σ (n + i)) : changed σ n (i + 1) = changed σ n i := by
  simp [changed, h, same_self]

theorem changed_change {σ n i} (h : σ (n + i + 1) ≠ σ (n + i)) : changed σ n (i + 1) = changed σ n i + 1 := by
  have : (σ (n + i)).same (σ (n + i + 1)) = false := by
    rw [← Bool.not_eq_true, same_iff]
    exact fun e => h e.symm
  simp [changed, this]

/-- A dead end where a deadline runs and the goal is not reached breaks the property, whatever the bound is. -/
theorem PastContext.dead_end {c : PastContext} {j : JudgedP} {k p q v} (form : j.form = .within k p q)
    (r : Reached c.base v) (dead : ∀ w ∈ c.base.edges v, w = v)
    (runs : p.Sat (fun i v => j.truth i v = .ok true) (fun _ => v) 0)
    (misses : ¬ q.Sat (fun i v => j.truth i v = .ok true) (fun _ => v) 0)
    (still : p.still = true ∧ q.still = true) : ¬ c.Holds j := by
  intro h
  obtain ⟨σ, n, b, same⟩ := r.behaves (τ := fun _ => v) rfl fun _ => .inl rfl
  have := h.sat σ b (by
    rw [form]
    exact fun i => ⟨n + i, by omega, .inr (by rw [same]; exact dead)⟩)
  rw [JudgedP.Sat, form] at this
  obtain ⟨i, _, sat⟩ := this n ((Form.sat_still (τ := fun _ => v) (m := 0) (same 0) still.1).mpr runs)
  exact misses ((Form.sat_still (τ := fun _ => v) (m := 0) (same i) still.2).mp sat)

end F0.V11
