import V11Past

/-!
# Properties of branching time

`V11Temporal` and `V11Past` leave open what a source asks of the graph of its states. This file reads the plain part of it: `possibly`,
`always_branch`, `inevitably`, `potentially_always` and `possibly_next` over a formula about one state, and Boolean
combinations of those.

As in the Rust lowering and engine (`lower/branching.rs`, `branch.rs`) and in `TypedTLA` (`Branching`):

- a formula is true or false at a state, and a property holds if its formula is true at **every** initial state;
- the runs from a state are those that go on (`Program.Progresses`): they change the state again and again, or are where no
  step changes it. So a model does not wait forever where it could move, and a dead end is a run that stays there;
- a state is on its own runs, so `possibly(p)` is true where `p` is;
- `possibly_next(p)` asks for a step to **another** state. A step that leaves the state as it is, also one that `next` gives,
  does not count;
- `always(p)` in such a formula means `always_branch(p)`. `eventually` and `leads_to` have no place in one.

Only what both older readers leave open is read here, in a model with no constraint, no symmetry and no clause of
fairness. An operator inside another one, `within(k)` around one and `possibly_fair` keep the answer that they had. `Branch.At`
says what nesting means, but no property with it is read.

This file is a part of the statement. What checks a certificate is in `V11BranchCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Formulas -/

/-- A formula about a state and the runs from it. -/
inductive Branch (α : Type) where
  | atom (a : α)
  | not (f : Branch α)
  | and (f g : Branch α)
  | or (f g : Branch α)
  | implies (f g : Branch α)
  /-- Some run reaches it. -/
  | possibly (f : Branch α)
  /-- It is true all along every run. -/
  | alwaysBranch (f : Branch α)
  /-- Every run reaches it. -/
  | inevitably (f : Branch α)
  /-- It is true all along some run. -/
  | potentiallyAlways (f : Branch α)
  /-- Some step goes to another state where it is true. -/
  | possiblyNext (f : Branch α)
  deriving DecidableEq, Repr

/-- A run from `v` that goes on. -/
structure Program.Onward (p : Program) (v : V) (σ : Nat → V) : Prop where
  from_ : σ 0 = v
  runs : p.Runs σ
  goes : p.Progresses σ

/-- Is the formula true at the state? -/
def Branch.At {α} (p : Program) (P : α → V → Prop) : Branch α → V → Prop
  | .atom a, v => P a v
  | .not f, v => ¬ f.At p P v
  | .and f g, v => f.At p P v ∧ g.At p P v
  | .or f g, v => f.At p P v ∨ g.At p P v
  | .implies f g, v => f.At p P v → g.At p P v
  | .possibly f, v => ∃ σ, p.Onward v σ ∧ ∃ n, f.At p P (σ n)
  | .alwaysBranch f, v => ∀ σ, p.Onward v σ → ∀ n, f.At p P (σ n)
  | .inevitably f, v => ∀ σ, p.Onward v σ → ∃ n, f.At p P (σ n)
  | .potentiallyAlways f, v => ∃ σ, p.Onward v σ ∧ ∀ n, f.At p P (σ n)
  | .possiblyNext f, v => ∃ w ∈ p.edges v, w ≠ v ∧ f.At p P w

def Branch.atoms {α} : Branch α → List α
  | .atom a => [a]
  | .not f | .possibly f | .alwaysBranch f | .inevitably f | .potentiallyAlways f | .possiblyNext f => f.atoms
  | .and f g | .or f g | .implies f g => f.atoms ++ g.atoms

/-- Is it about one state only? -/
def Branch.still {α} : Branch α → Bool
  | .atom _ => true
  | .not f => f.still
  | .and f g | .or f g | .implies f g => f.still && g.still
  | .possibly _ | .alwaysBranch _ | .inevitably _ | .potentiallyAlways _ | .possiblyNext _ => false

/-- Is no operator inside another one? -/
def Branch.flat {α} : Branch α → Bool
  | .atom _ => true
  | .not f => f.flat
  | .and f g | .or f g | .implies f g => f.flat && g.flat
  | .possibly f | .alwaysBranch f | .inevitably f | .potentiallyAlways f | .possiblyNext f => f.still

/-! ## Reading the source -/

/-- A formula as the source writes it. Atoms, named formulas and `extra` are as in `formula`. -/
def branchFormula (env : Env) (state : Nat) : Nat → Nat → String → List Callable → Expr → M (Branch Nat × List Callable)
  | 0, _, _, _, _ => .error .fuel
  | n + 1, d, owner, extra, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    let one := fun (f : Branch Nat → Branch Nat) (e : Expr) => do
      let (p, extra) ← branchFormula env state n d owner extra e
      pure (f p, extra)
    let two := fun (f : Branch Nat → Branch Nat → Branch Nat) (a b : Expr) => do
      let (p, extra) ← branchFormula env state n d owner extra a
      let (q, extra) ← branchFormula env state n d owner extra b
      pure (f p q, extra)
    let inline := fun (x : Ident) (t ret : Option TypeExpr) (body : Expr) => do
      let f ← inlined env state owner x t ret body s
      pure (Branch.atom (env.funcs.length + extra.length), extra ++ [f])
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => branchFormula env state n (d + 1) o extra e
      | none => do pure (.atom (← predicateAt env state p s), extra)
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es with
      | [f], [e] =>
        if f.text == "possibly" then one .possibly e else
        if f.text == "always_branch" then one .alwaysBranch e else
        if f.text == "always" then one .alwaysBranch e else
        if f.text == "inevitably" then one .inevitably e else
        if f.text == "potentially_always" then one .potentiallyAlways e else
        if f.text == "possibly_next" then one .possiblyNext e else no "temporal operator" s
      | fs, [] =>
        if fs.any (otherOperators.contains ·.text) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => branchFormula env state n (d + 1) o extra e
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

/-- One entry of `properties`, as in `property`. -/
def branchProperty (env : Env) (state : Nat) (e : Expr) : M (Branch Nat × List Callable) := do
  let .mk k s := e
  let (f, extra) ← match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => branchFormula env state elabFuel 0 o [] e
      | none => no "a function to Temporal" s
    | _ => branchFormula env state elabFuel 0 "" [] e
  unless f.flat do no "a branching operator inside another one" s
  pure (f, extra)

/-- A property that is judged here, with a table of its own as in `JudgedT`. -/
structure JudgedW where
  at_ : Occurrence
  table : Prog
  form : Branch Nat

def judgedOfW (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedW := do
  let (f, extra) ← branchProperty env state q.written
  let t ← link { env with funcs := env.funcs ++ extra } (f.atoms.map (false, ·))
  pure ⟨q.at_, { t with defs }, f⟩

/-- What both older readers leave open is read again. Everything else keeps its answer. -/
def further (env : Env) (defs : Defs) (state : Nat) (past : List JudgedP) (a : Answer) : Option JudgedW :=
  if a.asked.unread && past.all (fun j => !decide (j.at_ = a.query.at_)) then
    match judgedOfW env defs state a.query with
    | .ok j => some j
    | .error _ => none
  else none

/-- The properties that are judged here, in source order. As in `timely`, there are none under a constraint, a symmetry
or a clause of fairness. -/
def branched (g : Graph) (m : String) : Except Refusal (List JudgedW) :=
  match answers g m, prepare g m, timely g m with
  | .error e, _, _ | _, _, .error e => .error e
  | _, .error e, _ => .error (.admission e)
  | .ok (f, as), .ok (plan, _), .ok past =>
    if f.clauses.isEmpty && as.any (·.asked.unread) then
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | none => .error (.gap (.name owner))
        | some state => .ok (as.filterMap (further env defs state past))
    else .ok []

structure BranchContext where
  /-- What `readP` gives. It alone decides the states, the steps, the refinements and every property that it reads. -/
  older : PastContext
  /-- The properties that are judged here, in source order. -/
  judged : List JudgedW

/-- The entry point for a model whose properties of branching time are judged. -/
def readW (g : Graph) (m : String) : Except Refusal BranchContext :=
  match readP g m with
  | .error e => .error e
  | .ok c => match branched g m with
    | .error e => .error e
    | .ok js => .ok ⟨c, js⟩

/-! ## What holds, and what fails -/

/-- The value of an atom, by the evaluator of `JudgedT`. -/
def JudgedW.truth (j : JudgedW) (i : Nat) (v : V) : Res Bool := JudgedT.truth ⟨j.at_, j.table, .atom i⟩ i v

/-- Is the predicate of this number true? -/
def JudgedW.Says (j : JudgedW) (i : Nat) (v : V) : Prop := j.truth i v = .ok true

def JudgedW.At (j : JudgedW) (p : Program) (v : V) : Prop := j.form.At p j.Says v

/-- Every predicate of the property has a meaning at `v`, without a fault. None is skipped, whatever another one says. -/
def JudgedW.Answers (j : JudgedW) (v : V) : Prop := ∀ i ∈ j.form.atoms, ∃ b, j.truth i v = .ok b

abbrev BranchContext.base (c : BranchContext) : Program := c.older.base

/-- The property holds: at every start, and every predicate in it has a value at every reachable state. -/
structure BranchContext.Holds (c : BranchContext) (j : JudgedW) : Prop where
  answers : ∀ v, Reached c.base v → j.Answers v
  sat : ∀ v ∈ c.base.starts, j.At c.base v

/-- What shows that a property fails. -/
inductive Failing where
  /-- A start where the formula is false. No single run shows that, for example, no run reaches a goal. -/
  | start (v : V)
  /-- For `always_branch(f)`: a path from a start to a state where `f` is false, last state first. -/
  | path (tr : List V)
  /-- For `inevitably(f)`: a run from a start that goes on, with `f` at none of its states. -/
  | run (l : Loop V)
  deriving DecidableEq

def Failing.Shows (p : Program) (P : Nat → V → Prop) (form : Branch Nat) : Failing → Prop
  | .start v => v ∈ p.starts ∧ ¬ form.At p P v
  | .path tr => ∃ f, form = .alwaysBranch f ∧ p.path tr ∧ ∃ v, tr.head? = some v ∧ ¬ f.At p P v
  | .run l => ∃ f, form = .inevitably f ∧ p.Behaves l.run ∧ p.Progresses l.run ∧ ∀ n, ¬ f.At p P (l.run n)

/-- The property fails, as this shows. The predicates have a value at every reachable state here too: the engine asks for
the values before it judges. -/
structure BranchContext.Fails (c : BranchContext) (j : JudgedW) (e : Failing) : Prop where
  answers : ∀ v, Reached c.base v → j.Answers v
  shows_ : e.Shows c.base j.Says j.form

def BoundW (g : Graph) (m : String) (scope : Coverage) (c : BranchContext) : Prop :=
  readW g m = .ok c ∧ c.base.scope = scope

/-- `SafeP` with the properties `ks` and `ps` that the older readers judge, and each property in `bs` holds. -/
def SafeW (g : Graph) (m : String) (scope : Coverage) (ks ps bs : List Occurrence) : Prop :=
  ∃ c, BoundW g m scope c ∧ SafeP g m scope ks ps ∧ ∀ k ∈ bs, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The model is safe, and the property at `k` fails. -/
def ViolationW (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (e : Failing) : Prop :=
  ∃ c, BoundW g m scope c ∧ SafeP g m scope [] [] ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Fails j e

/-! ## The older semantics is unchanged -/

theorem readW_parts {g m c} (h : readW g m = .ok c) : readP g m = .ok c.older ∧ branched g m = .ok c.judged := by
  unfold readW at h
  split at h <;> try contradiction
  rename_i t read
  split at h <;> try contradiction
  rename_i js all
  cases h
  exact ⟨read, all⟩

theorem boundP_of_boundW {g m scope c} (h : BoundW g m scope c) : BoundP g m scope c.older :=
  ⟨(readW_parts h.1).1, h.2⟩

/-- **Projection.** Judging more properties never makes a model safe that was not, or an older property true. -/
theorem safeP_of_safeW {g m scope ks ps bs} : SafeW g m scope ks ps bs → SafeP g m scope ks ps
  | ⟨_, _, safe, _⟩ => safe

theorem safeP_of_violationW {g m scope k e} : ViolationW g m scope k e → SafeP g m scope [] []
  | ⟨_, _, safe, _⟩ => safe

/-- With no property judged here it says what `SafeP` says. -/
theorem safeW_nil {g m scope c ks ps} (bound : BoundW g m scope c) : SafeW g m scope ks ps [] ↔ SafeP g m scope ks ps :=
  ⟨safeP_of_safeW, fun s => ⟨c, bound, s, by simp⟩⟩

/-! ## Each property is the one that the source writes -/

/-- `j` runs what `q` says, read against `env`. -/
structure JudgedW.Reads (j : JudgedW) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  form : ∃ extra, branchProperty env state q.written = .ok (j.form, extra) ∧ ∃ defs linked, defsOf env = .ok defs ∧
    link { env with funcs := env.funcs ++ extra } (j.form.atoms.map (false, ·)) = .ok linked ∧
    j.table = { linked with defs }

theorem judgedOfW_reads {env defs state q j} (types : defsOf env = .ok defs)
    (h : judgedOfW env defs state q = .ok j) : j.Reads env state q := by
  simp only [judgedOfW, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i x read
  obtain ⟨f, extra⟩ := x
  dsimp only at h
  split at h <;> try contradiction
  rename_i t linked
  cases h
  exact ⟨rfl, extra, read, defs, t, types, linked, rfl⟩

theorem further_some {env defs state past a j} (h : further env defs state past a = some j) :
    a.asked.unread = true ∧ (∀ i ∈ past, i.at_ ≠ a.query.at_) ∧ judgedOfW env defs state a.query = .ok j := by
  unfold further at h
  split at h
  · rename_i open_
    split at h <;> cases h
    simp only [Bool.and_eq_true, List.all_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at open_
    exact ⟨open_.1, open_.2, by assumption⟩
  · cases h

/-- **Each property that is judged here is one that both older readers left without a meaning**, and it is read as the
source writes it, in a model without a clause of fairness. -/
theorem branched_reads {g m plan fs f as past js} (p : prepare g m = .ok (plan, fs)) (asks : answers g m = .ok (f, as))
    (old : timely g m = .ok past) (h : branched g m = .ok js) : (js ≠ [] → f.clauses = []) ∧
      ∀ j ∈ js, ∃ a ∈ as, a.asked.unread = true ∧ (∀ i ∈ past, i.at_ ≠ a.query.at_) ∧
        ∃ env owner state, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧ j.Reads env state a.query := by
  unfold branched at h
  rw [asks, p, old] at h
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
    obtain ⟨open_, new, read⟩ := further_some e
    exact ⟨a, ha, open_, new, env, owner, state, reads, place, judgedOfW_reads types read⟩
  · cases h
    simp

theorem filterMapW_places {f : Answer → Option JudgedW} (h : ∀ a j, f a = some j → j.at_ = a.query.at_) :
    ∀ as : List Answer, ((as.filterMap f).map (·.at_)).Sublist (as.map (·.query.at_))
  | [] => .slnil
  | a :: as => by
    cases e : f a with
    | none =>
      rw [List.filterMap_cons_none e]
      exact .cons _ (filterMapW_places h as)
    | some j =>
      rw [List.filterMap_cons_some e, List.map_cons, List.map_cons, h a j e]
      exact .cons_cons _ (filterMapW_places h as)

/-- No two of them have the same place. -/
theorem branched_distinct {g m js} (h : branched g m = .ok js) : (js.map (·.at_)).Nodup := by
  unfold branched at h
  split at h <;> try contradiction
  rename_i f as plan fs past asks p old
  split at h
  · split at h <;> try contradiction
    rename_i env defs owner s
    split at h <;> try contradiction
    cases h
    refine List.Nodup.sublist (filterMapW_places (fun a j e =>
      (judgedOfW_reads (scene_reads s).2 (further_some e).2.2).place) as) ?_
    have := queries_distinct (answers_fits p asks).1
    rwa [List.map_map] at this
  · cases h
    simp

/-- So a place names one of them. -/
theorem branched_unique {js : List JudgedW} (h : (js.map (·.at_)).Nodup) {i j} (hi : i ∈ js) (hj : j ∈ js)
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

/-! ## Runs that go on -/

/-- There is a path of steps, of any length, from the first state to the second. -/
inductive Reaches (p : Program) : V → V → Prop where
  | here (v : V) : Reaches p v v
  | step {v w x : V} : w ∈ p.edges v → Reaches p w x → Reaches p v x

/-- **If each state of `I` is a dead end or has a step to another state of `I`, a run stays in `I` and goes on.** -/
theorem Program.stays {p : Program} (I : V → Prop)
    (h : ∀ v, I v → (∀ w ∈ p.edges v, w = v) ∨ ∃ w ∈ p.edges v, w ≠ v ∧ I w) {v} (hv : I v) :
    ∃ σ, p.Onward v σ ∧ ∀ n, I (σ n) := by
  classical
  let next : {v // I v} → {v // I v} := fun x =>
    if e : ∃ w ∈ p.edges x.1, w ≠ x.1 ∧ I w then ⟨e.choose, e.choose_spec.2.2⟩ else x
  have moves : ∀ x, (∀ w ∈ p.edges x.1, w = x.1) ∧ next x = x ∨ (next x).1 ∈ p.edges x.1 ∧ (next x).1 ≠ x.1 := by
    intro x
    by_cases e : ∃ w ∈ p.edges x.1, w ≠ x.1 ∧ I w
    · right
      simp only [next, dite_eq_left e]
      exact ⟨e.choose_spec.1, e.choose_spec.2.1⟩
    · left
      exact ⟨(h x.1 x.2).resolve_right e, by simp only [next, dite_eq_right e]⟩
  let run : Nat → {v // I v} := fun n => Nat.rec ⟨v, hv⟩ (fun _ x => next x) n
  refine ⟨fun n => (run n).1, ⟨rfl, fun n => ?_, fun n => ⟨n, Nat.le_refl n, ?_⟩⟩, fun n => (run n).2⟩
  · rcases moves (run n) with ⟨_, e⟩ | ⟨step, _⟩
    · exact .inl (congrArg Subtype.val e)
    · exact .inr step
  · rcases moves (run n) with ⟨dead, _⟩ | ⟨_, ne⟩
    · exact .inr dead
    · exact .inl ne

/-- Some run that goes on starts at each state. -/
theorem Program.onward (p : Program) (v : V) : ∃ σ, p.Onward v σ := by
  obtain ⟨σ, h, _⟩ := p.stays (fun _ => True) (fun v _ => by
    by_cases e : ∀ w ∈ p.edges v, w = v
    · exact .inl e
    · simp only [Classical.not_forall] at e
      obtain ⟨w, hw, ne⟩ := e
      exact .inr ⟨w, hw, ne, trivial⟩) (v := v) trivial
  exact ⟨σ, h⟩

/-- The rest of a run is one. -/
theorem Program.Onward.drop {p : Program} {v σ} (h : p.Onward v σ) (n : Nat) : p.Onward (σ n) fun i => σ (n + i) := by
  refine ⟨rfl, fun i => h.runs (n + i), fun i => ?_⟩
  obtain ⟨m, le, go⟩ := h.goes (n + i)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  exact ⟨i + d, by omega, by simpa only [Nat.add_assoc] using go⟩

/-- A step before a run gives one. -/
theorem Program.Onward.cons {p : Program} {v w σ} (step : w ∈ p.edges v) (h : p.Onward w σ) :
    p.Onward v fun | 0 => v | n + 1 => σ n := by
  refine ⟨rfl, fun n => ?_, fun n => ?_⟩
  · cases n with
    | zero =>
      show σ 0 = v ∨ σ 0 ∈ p.edges v
      exact .inr (h.from_.symm ▸ step)
    | succ n => exact h.runs n
  · obtain ⟨m, le, go⟩ := h.goes n
    exact ⟨m + 1, by omega, go⟩

theorem Program.Onward.reaches {p : Program} {v σ} (h : p.Onward v σ) (n : Nat) : Reaches p v (σ n) := by
  induction n generalizing v σ with
  | zero => exact h.from_ ▸ .here _
  | succ n ih =>
    have rest := ih (h.drop 1)
    rw [Nat.add_comm 1 n] at rest
    rcases h.runs 0 with same | step
    · rw [← h.from_, ← same]
      exact rest
    · exact .step (h.from_ ▸ step) rest

/-- Each state that a path reaches is on a run that goes on. -/
theorem Reaches.onward {p : Program} {v w} (h : Reaches p v w) : ∃ σ, p.Onward v σ ∧ ∃ n, σ n = w := by
  induction h with
  | here v =>
    obtain ⟨σ, go⟩ := p.onward v
    exact ⟨σ, go, 0, go.from_⟩
  | step step _ ih =>
    obtain ⟨σ, go, n, e⟩ := ih
    exact ⟨_, go.cons step, n + 1, e⟩

/-! ## What the operators say of the graph -/

section Graph
variable {α : Type} {p : Program} {P : α → V → Prop} {f : Branch α} {v : V}

/-- **`possibly` is reachability.** Whether runs go on makes no difference to it. -/
theorem Branch.possibly_iff : (Branch.possibly f).At p P v ↔ ∃ w, Reaches p v w ∧ f.At p P w := by
  constructor
  · rintro ⟨σ, go, n, h⟩
    exact ⟨_, go.reaches n, h⟩
  · rintro ⟨w, r, h⟩
    obtain ⟨σ, go, n, rfl⟩ := r.onward
    exact ⟨σ, go, n, h⟩

theorem Branch.alwaysBranch_iff : (Branch.alwaysBranch f).At p P v ↔ ∀ w, Reaches p v w → f.At p P w := by
  constructor
  · intro h w r
    obtain ⟨σ, go, n, rfl⟩ := r.onward
    exact h σ go n
  · exact fun h σ go n => h _ (go.reaches n)

/-- The two operators about a whole run are each other's opposite. -/
theorem Branch.potentiallyAlways_iff :
    (Branch.potentiallyAlways f).At p P v ↔ ¬ (Branch.inevitably (.not f)).At p P v := by
  simp only [Branch.At, Classical.not_forall, not_exists, Classical.not_not, exists_prop]

/-- **A dead end is a run.** What is not true there is not inevitable, and what is may stay so. -/
theorem Branch.dead_end (dead : ∀ w ∈ p.edges v, w = v) :
    ((Branch.inevitably f).At p P v → f.At p P v) ∧ (f.At p P v → (Branch.potentiallyAlways f).At p P v) := by
  have rest : p.Onward v fun _ => v := ⟨rfl, fun _ => .inl rfl, fun n => ⟨n, Nat.le_refl n, .inr dead⟩⟩
  exact ⟨fun h => (h _ rest).elim fun _ h => h, fun h => ⟨_, rest, fun _ => h⟩⟩

/-- **Waiting is no run where a step changes the state.** -/
theorem Branch.no_waiting {w} (step : w ∈ p.edges v) (ne : w ≠ v) : ¬ p.Onward v fun _ => v := fun h => by
  obtain ⟨_, _, h | h⟩ := h.goes 0
  · exact h rfl
  · exact ne (h w step)

/-- **A step to the same state is no next one.** -/
theorem Branch.no_next (dead : ∀ w ∈ p.edges v, w = v) : ¬ (Branch.possiblyNext f).At p P v :=
  fun ⟨w, step, ne, _⟩ => ne (dead w step)

end Graph

/-- The last state of a path is reached from its first one. -/
theorem Program.path_reaches {p : Program} : ∀ {tr v}, p.path (v :: tr) → ∃ s ∈ p.starts, Reaches p s v
  | [], v, h => ⟨v, h, .here v⟩
  | w :: tr, v, h => by
    obtain ⟨s, start, r⟩ := path_reaches (tr := tr) h.1
    refine ⟨s, start, ?_⟩
    clear start
    have step := h.2
    clear h
    induction r with
    | here => exact .step step (.here v)
    | step first _ ih => exact .step first (ih step)

/-- **Whatever shows a failure, the formula is false at a start.** -/
theorem Failing.Shows.start {p : Program} {P form} {e : Failing} (h : e.Shows p P form) :
    ∃ v ∈ p.starts, ¬ form.At p P v := by
  cases e with
  | start v => exact ⟨v, h.1, h.2⟩
  | path tr =>
    obtain ⟨f, rfl, path, v, head, bad⟩ := h
    cases tr with
    | nil => cases path
    | cons w tr =>
      cases head
      obtain ⟨s, start, r⟩ := Program.path_reaches path
      exact ⟨s, start, fun all => bad (Branch.alwaysBranch_iff.mp all _ r)⟩
  | run l =>
    obtain ⟨f, rfl, b, goes, never⟩ := h
    exact ⟨_, b.1, fun all => (all _ ⟨rfl, b.2, goes⟩).elim never⟩

/-! ## Never both -/

/-- No property holds and fails. -/
theorem exclusiveW {g m scope scope' ks ps bs k e} (safe : SafeW g m scope ks ps bs) (mem : k ∈ bs) :
    ¬ ViolationW g m scope' k e := by
  rintro ⟨d, hd, _, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, place', h⟩ := holds k mem
  cases branched_unique (branched_distinct (readW_parts hc.1).2) hi hj (place.trans place'.symm)
  obtain ⟨v, start, no⟩ := bad.shows_.start
  exact no (h.sat v start)

/-- A property that is not judged here neither holds nor fails here. -/
theorem unbranched {g m c k} (h : readW g m = .ok c) (none : ∀ j ∈ c.judged, j.at_ ≠ k) :
    (∀ scope ks ps bs, k ∈ bs → ¬ SafeW g m scope ks ps bs) ∧ ∀ scope e, ¬ ViolationW g m scope k e := by
  constructor
  · rintro scope ks ps bs mem ⟨d, hd, _, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨j, hj, e, _⟩ := holds k mem
    exact none j hj e
  · rintro scope e ⟨d, hd, _, j, hj, at_, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact none j hj at_

/-- One reachable state where a predicate faults leaves the property without a proof and without a refutation. -/
theorem BranchContext.unanswered {c : BranchContext} {j v} (r : Reached c.base v) (no : ¬ j.Answers v) :
    ¬ c.Holds j ∧ ∀ e, ¬ c.Fails j e :=
  ⟨fun h => no (h.answers v r), fun _ h => no (h.answers v r)⟩

end F0.V11
