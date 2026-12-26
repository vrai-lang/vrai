import V11Branch
import V11Chance

/-!
# Properties about chances

`V11Temporal`, `V11Past` and `V11Branch` leave open what a source asks with `almost_surely`, `positively_all` and
`positively_exists`. This file reads them, over `eventually(P)` with a predicate `P` of one state, and says what they mean for the
model. `V11Chance` has the meaning for any list of choices.

As in the Rust lowering, validation and engine (`lower/probability.rs`, `spock_ir/src/probability.rs`,
`search/probability_check.rs`):

- each arm of `next` is one choice of the scheduler. `random x in S { .. }` in an arm gives that choice an outcome for each element
  of `S`, and an arm without a draw has one outcome. An arm that gives no state, also one that draws from an empty set, is no
  choice;
- a choice that leaves the state as it is, is a choice. The scheduler may take it forever;
- where there is no choice the state stays as it is, and a goal that is true at the start counts as reached;
- a property holds if it does at **every** initial state.

What decides which choices there are is not in the set of steps: one arm with two outcomes and two arms with one outcome
each give the same steps. So the arms are run one by one here, by the evaluator of the steps, and `Program.choices_edges` says
that their outcomes together are exactly the steps.

Only a whole property may be such a question, and every property of the model must be one. An arm has only `let` and
`require` before the one place where it gives a state. `init` draws nothing, and some arm of `next` does. There is no constraint, no
symmetry and no clause of fairness (a model with a `view` is refused by `prepare`). The engine asks for the same. Anything else keeps the answer that it had.

This file is a part of the statement. What checks a certificate is in `V11ProbCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## The choices -/

/-- The fuel that is left for the arms of an action that is run with `budget`. -/
def armFuel : Nat := 1099511627774

/-- Each arm of `next` on its own, from the state `v`. -/
def Program.rows (p : Program) (v : V) : List Run :=
  match nth p.prog.acts p.next with
  | some (.arms as) => as.map (run p.prog armFuel [v])
  | some a => [run p.prog (armFuel + 1) [v] a]
  | none => []

/-- The outcomes of an arm. One without any is no choice. -/
def Run.support : Run → Option (List V)
  | .done (w :: ws) _ => some (w :: ws)
  | _ => none

/-- The choices at a state, in source order, each with its outcomes. -/
def Program.choices (p : Program) (v : V) : List (List V) := (p.rows v).filterMap Run.support

/-- Does the arm end in a draw? -/
def draws : Nat → Expr → Bool
  | 0, _ => false
  | n + 1, .mk k _ => match k with
    | .block (.mk _ e _) => draws n e
    | .random .. => true
    | _ => false

/-- The arms of the body of `next`. -/
def armsWritten : Nat → Expr → List Expr
  | 0, _ => []
  | n + 1, .mk k s => match k with
    | .any [] (.arms as) => as
    | .block (.mk [] e _) => armsWritten n e
    | _ => [.mk k s]

/-- Does the arm have one place that gives states, after conditions and values only? `drawn` says that it ends in a draw. A choice of
the scheduler inside of an arm (`one_of`, `any`) has the same form as a draw, and is refused: nothing but the draw may be one. -/
def solo (drawn : Bool) : Nat → Act → Bool
  | 0, _ => false
  | n + 1, a => match a with
    | .require _ a | .let_ _ a => solo drawn n a
    | .ret _ => !drawn
    | .any _ (.ret _) => drawn
    | _ => false

/-- May the action draw anywhere? Only the places that give a state can. -/
def mayDraw : Nat → Expr → Bool
  | 0, _ => true
  | n + 1, .mk k _ => match k with
    | .random .. => true
    | .block (.mk _ e _) | .any _ (.block (.mk _ e _)) => mayDraw n e
    | .any _ (.arms es) => es.any (mayDraw n)
    | .if_ _ (.mk _ t _) e => mayDraw n t || e.toList.any (mayDraw n)
    | .match_ _ as => as.any fun | .mk _ e _ => mayDraw n e
    | .guardedMatch _ as => as.any fun | (.mk _ e _, _) => mayDraw n e
    | _ => false

/-- The actions that these ones run, by their places. Too many are none. -/
def ran (p : Prog) : Nat → List Nat → List Nat → Option (List Nat)
  | _, [], done => some done
  | 0, _ :: _, _ => none
  | n + 1, i :: rest, done =>
    if done.any (Nat.beq i) then ran p n rest done else
    match nth p.acts i with
    | none => none
    | some a => ran p n (((actCalls budget a).filter (·.1)).map (·.2) ++ rest) (i :: done)

/-- The action that a setting names, by its place among the actions. -/
def actionSet (env : Env) (plan : Plan) (m key : String) : Option Nat :=
  match entryItems plan.view.graph with
  | .ok (_, all) => match selectModel m (all.filter (!isTest ·)) with
    | .ok model => match setting (entriesOf model) key with
      | some (e, _) => match SourceSem.pair e with
        | some (o, a) => (callable env.acts o.text a.text).map (·.1)
        | none => none
      | none => none
    | _ => none
  | _ => none

/-- Is the model one whose arms are choices with chances: `next` has only arms with one place that gives states, one of them draws,
and `init` does not? -/
def chancy (env : Env) (plan : Plan) (m : String) (p : Program) : Bool :=
  match actionSet env plan m "init", actionSet env plan m "next" with
  | some i, some k => Nat.beq k p.next &&
    (match nth env.acts k, nth p.prog.acts k with
    | some c, some a =>
      let es := (armsWritten elabFuel (.mk (.block c.item.body) c.item.span)).map (draws elabFuel)
      let as := match a with | .arms as => as | a => [a]
      Nat.beq es.length as.length && (es.zip as).all (fun (d, a) => solo d elabFuel a) && es.any id
    | _, _ => false) &&
    match ran p.prog elabFuel [i] [] with
    | some is => is.all fun i => match nth env.acts i with
      | some c => !mayDraw elabFuel (.mk (.block c.item.body) c.item.span)
      | none => false
    | none => false
  | _, _ => false

/-! ## Reading the source -/

def questionNamed (f : String) : Option Question :=
  if f == "almost_surely" then some .almostSurely else
  if f == "positively_all" then some .positivelyAll else
  if f == "positively_exists" then some .positivelyExists else none

/-- A question as the source writes it, with its goal by its place among the functions. The goal is read as an atom of
`branchFormula`. -/
def questionOf (env : Env) (state : Nat) : Nat → Nat → String → Expr → M (Question × Nat × List Callable)
  | 0, _, _, _ => .error .fuel
  | n + 1, d, owner, .mk k s =>
    if Nat.blt namedDepth d then no "a formula that refers to itself" s else
    match k with
    | .path p => match formulaAt env "Temporal" p with
      | some (o, e) => questionOf env state n (d + 1) o e
      | none => no "temporal formula" s
    | .block (.mk [] e _) => questionOf env state n d owner e
    | .call (.mk (.path p) _) args => do
      let es ← plain args s
      match p.segments, es with
      | [f], [.mk (.call (.mk (.path ⟨[g], _⟩) _) inner) _] =>
        let some q := questionNamed f.text | no "probability operator" s
        unless g.text == "eventually" do no "probability of something else than eventually" s
        let [goal] ← plain inner s | no "eventually takes one predicate" s
        match ← branchFormula env state elabFuel d none owner [] goal with
        | (.atom i, extra) => pure (q, i, extra)
        | _ => no "probability of a formula" s
      | fs, [] =>
        if fs.any (fun f => otherOperators.contains f.text || (questionNamed f.text).isSome) then no "temporal operator" s else
        match formulaAt env "Temporal" p with
        | some (o, e) => questionOf env state n (d + 1) o e
        | none => no "temporal formula" s
      | _, _ => no "temporal operator" s
    | _ => no "temporal formula" s

/-- A property that is judged here, with a table of its own as in `JudgedT`. -/
structure JudgedQ where
  at_ : Occurrence
  table : Prog
  ask : Question
  goal : Nat

/-- One entry of `properties`, as in `property`. -/
def judgedOfQ (env : Env) (defs : Defs) (state : Nat) (q : Query) : M JudgedQ := do
  let (ask, goal, extra) ← questionOf env state elabFuel 0 "" q.written
  let t ← link { env with funcs := env.funcs ++ extra } [(false, goal)]
  pure ⟨q.at_, { t with defs }, ask, goal⟩

/-- The properties that are judged here, in source order: all of the model or none. `readW` gives the program, and the older
readers must have left every property open. -/
def questions (g : Graph) (m : String) : Except Refusal (List JudgedQ) :=
  match readW g m, answers g m, prepare g m with
  | .error e, _, _ | _, .error e, _ => .error e
  | _, _, .error e => .error (.admission e)
  | .ok c, .ok (f, as), .ok (plan, _) =>
    if f.clauses.isEmpty && as.all (·.asked.unread) && c.older.judged.isEmpty && c.judged.isEmpty then
      match scene plan m with
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)
      | .ok (env, defs, owner) => match declAt env owner with
        | none => .error (.gap (.name owner))
        | some state =>
          if chancy env plan m c.base then
            match as.mapM fun a => judgedOfQ env defs state a.query with
            | .ok js => .ok js
            | .error _ => .ok []
          else .ok []
    else .ok []

structure ProbContext where
  /-- What `readW` gives. It alone decides the states, the steps, the refinements and every property that it reads. -/
  older : BranchContext
  /-- The properties that are judged here, in source order. -/
  judged : List JudgedQ

/-- The entry point for a model whose properties about chances are judged. -/
def readQ (g : Graph) (m : String) : Except Refusal ProbContext :=
  match readW g m with
  | .error e => .error e
  | .ok c => match questions g m with
    | .error e => .error e
    | .ok js => .ok ⟨c, js⟩

/-! ## What holds, and what fails -/

/-- The value of the goal, by the evaluator of `JudgedT`. -/
def JudgedQ.truth (j : JudgedQ) (v : V) : Res Bool := JudgedT.truth ⟨j.at_, j.table, .atom j.goal⟩ j.goal v

def JudgedQ.Goal (j : JudgedQ) (v : V) : Prop := j.truth v = .ok true

/-- The goal has a value at `v`, without a fault. -/
def JudgedQ.Answers (j : JudgedQ) (v : V) : Prop := ∃ b, j.truth v = .ok b

abbrev ProbContext.base (c : ProbContext) : Program := c.older.base

/-- The property holds: at every start and for all weights, and the goal has a value at every reachable state. -/
structure ProbContext.Holds (c : ProbContext) (j : JudgedQ) : Prop where
  answers : ∀ v, Reached c.base v → j.Answers v
  sat : ∀ v ∈ c.base.starts, j.ask.Always c.base.choices j.Goal v

/-- The property fails at this start, and it does so for all weights. The engine shows no more than the start either: no single
run shows a chance. The goal has a value at every reachable state here too. -/
structure ProbContext.Fails (c : ProbContext) (j : JudgedQ) (v : V) : Prop where
  answers : ∀ v, Reached c.base v → j.Answers v
  start : v ∈ c.base.starts
  never : j.ask.Never c.base.choices j.Goal v

def BoundQ (g : Graph) (m : String) (scope : Coverage) (c : ProbContext) : Prop :=
  readQ g m = .ok c ∧ c.base.scope = scope

/-- The model is safe, and each property in `qs` holds. No older reader judges a property of a model with one of these. -/
def SafeQ (g : Graph) (m : String) (scope : Coverage) (qs : List Occurrence) : Prop :=
  ∃ c, BoundQ g m scope c ∧ SafeP g m scope [] [] ∧ ∀ k ∈ qs, ∃ j ∈ c.judged, j.at_ = k ∧ c.Holds j

/-- The model is safe, and the property at `k` fails at the start `v`. -/
def ViolationQ (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (v : V) : Prop :=
  ∃ c, BoundQ g m scope c ∧ SafeP g m scope [] [] ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.Fails j v

/-! ## The choices are the steps -/

/-- The candidate states of a run. -/
def Run.states : Run → List V
  | .done ws _ => ws
  | .gap _ => []

theorem runs_states {α} {f : α → Run} : ∀ {xs ws b}, runs f xs = .done ws b →
    ∀ w, w ∈ ws ↔ ∃ x ∈ xs, w ∈ (f x).states
  | [], ws, b, h, w => by
    cases h
    simp
  | x :: xs, ws, b, h, w => by
    rw [runs] at h
    cases e : f x with
    | gap g => rw [e] at h; cases h
    | done us a =>
      cases r : runs f xs with
      | gap g => rw [e, r] at h; cases h
      | done vs c =>
        rw [e, r] at h
        cases h
        simp only [List.mem_append, runs_states r w, List.mem_cons, exists_eq_or_imp, e, Run.states]

/-- What `next` gives is what its body gives, one step of fuel later. -/
theorem run_body (p : Prog) (n f : Nat) (v : V) : run p (n + 2) [] (.call f [.lit v]) =
    match nth p.acts f with | some b => run p (n + 1) [v] b | none => .gap (.frame "action") := by
  rfl

theorem run_arms (p : Prog) (n : Nat) (env : List V) (as : List Act) : run p (n + 1) env (.arms as) = runs (run p n env) as := rfl

/-- **The outcomes of the arms are the candidates of `next`.** -/
theorem Program.rows_transition {p : Program} {v ws b} (h : p.transition v = .done ws b) (w : V) :
    w ∈ ws ↔ ∃ r ∈ p.rows v, w ∈ r.states := by
  have h : run p.prog (armFuel + 2) [] (.call p.next [.lit v]) = .done ws b := h
  rw [run_body] at h
  unfold Program.rows
  split at h
  · rename_i a e
    rw [e]
    split
    · rename_i as e
      cases e
      rw [run_arms] at h
      simp only [runs_states h w, List.mem_map]
      exact ⟨fun ⟨a, ha, hw⟩ => ⟨_, ⟨a, ha, rfl⟩, hw⟩, fun ⟨_, ⟨a, ha, e⟩, hw⟩ => ⟨a, ha, e ▸ hw⟩⟩
    · rename_i e
      cases e
      simp only [List.mem_singleton, exists_eq_left, h, Run.states]
    · rename_i e
      cases e
  · cases h

/-- Every choice has an outcome. -/
theorem Program.choices_live {p : Program} {v : V} : ∀ os ∈ p.choices v, os ≠ [] := by
  intro os h
  obtain ⟨r, _, e⟩ := List.mem_filterMap.mp h
  unfold Run.support at e
  split at e <;> cases e
  simp

/-- **The outcomes of all choices together are the steps**, the ones that the invariants and every other check are about. -/
theorem Program.choices_edges {p : Program} {v ws f} (h : p.look v = .ok (ws, f)) (w : V) :
    w ∈ p.edges v ↔ ∃ os ∈ p.choices v, w ∈ os := by
  have t : ∃ b, p.transition v = .done ws b := by
    unfold Program.look at h
    split at h <;> try contradiction
    rename_i us b e
    refine ⟨b, ?_⟩
    rw [e]
    dsimp only at h
    repeat' split at h
    all_goals first | contradiction | (cases h; rfl)
  obtain ⟨b, t⟩ := t
  simp only [Program.edges, h, mem_dedup, Program.rows_transition t w, Program.choices, List.mem_filterMap]
  constructor
  · rintro ⟨r, hr, hw⟩
    cases r with
    | gap g => cases hw
    | done us c =>
      cases us with
      | nil => cases hw
      | cons u us => exact ⟨_, ⟨_, hr, rfl⟩, hw⟩
  · rintro ⟨os, ⟨r, hr, e⟩, hw⟩
    unfold Run.support at e
    split at e <;> cases e
    exact ⟨_, hr, hw⟩

/-- So a state without a choice is one without a step. -/
theorem Program.choices_none {p : Program} {v ws f} (h : p.look v = .ok (ws, f)) : p.choices v = [] ↔ p.edges v = [] := by
  simp only [List.eq_nil_iff_forall_not_mem]
  constructor
  · intro none w hw
    obtain ⟨os, hos, _⟩ := (Program.choices_edges h w).mp hw
    exact none os hos
  · intro none os hos
    obtain ⟨w, hw⟩ := List.exists_mem_of_ne_nil _ (Program.choices_live os hos)
    exact none w ((Program.choices_edges h w).mpr ⟨os, hos, hw⟩)

/-! ## The older semantics is unchanged -/

theorem readQ_parts {g m c} (h : readQ g m = .ok c) : readW g m = .ok c.older ∧ questions g m = .ok c.judged := by
  unfold readQ at h
  split at h <;> try contradiction
  rename_i t read
  split at h <;> try contradiction
  rename_i js all
  cases h
  exact ⟨read, all⟩

theorem boundW_of_boundQ {g m scope c} (h : BoundQ g m scope c) : BoundW g m scope c.older :=
  ⟨(readQ_parts h.1).1, h.2⟩

/-- **Projection.** Judging more properties never makes a model safe that was not. -/
theorem safeP_of_safeQ {g m scope qs} : SafeQ g m scope qs → SafeP g m scope [] []
  | ⟨_, _, safe, _⟩ => safe

theorem safeP_of_violationQ {g m scope k v} : ViolationQ g m scope k v → SafeP g m scope [] []
  | ⟨_, _, safe, _⟩ => safe

/-- With no property judged here it says that the model is safe. -/
theorem safeQ_nil {g m scope c} (bound : BoundQ g m scope c) : SafeQ g m scope [] ↔ SafeP g m scope [] [] :=
  ⟨safeP_of_safeQ, fun s => ⟨c, bound, s, by simp⟩⟩

/-! ## Each property is the one that the source writes -/

/-- `j` runs what `q` says, read against `env`. -/
structure JudgedQ.Reads (j : JudgedQ) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  form : ∃ extra, questionOf env state elabFuel 0 "" q.written = .ok (j.ask, j.goal, extra) ∧ ∃ defs linked, defsOf env = .ok defs ∧
    link { env with funcs := env.funcs ++ extra } [(false, j.goal)] = .ok linked ∧ j.table = { linked with defs }

theorem judgedOfQ_reads {env defs state q j} (types : defsOf env = .ok defs)
    (h : judgedOfQ env defs state q = .ok j) : j.Reads env state q := by
  simp only [judgedOfQ, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i x read
  obtain ⟨ask, goal, extra⟩ := x
  dsimp only at h
  split at h <;> try contradiction
  rename_i t linked
  cases h
  exact ⟨rfl, extra, read, defs, t, types, linked, rfl⟩

theorem judged_reads {env defs state} (types : defsOf env = .ok defs) : ∀ {as : List Answer} {js : List JudgedQ},
    as.mapM (fun a => judgedOfQ env defs state a.query) = .ok js →
      js.map (·.at_) = as.map (·.query.at_) ∧ ∀ j ∈ js, ∃ a ∈ as, j.Reads env state a.query
  | [], js, h => by
    simp only [List.mapM_nil, Pure.pure, Except.pure] at h
    cases h
    exact ⟨rfl, by simp⟩
  | a :: as, js, h => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i j e
    split at h <;> try contradiction
    rename_i js r
    cases h
    obtain ⟨places, all⟩ := judged_reads types r
    have one := judgedOfQ_reads types e
    refine ⟨by rw [List.map_cons, List.map_cons, one.place, places], fun i hi => ?_⟩
    rcases List.mem_cons.mp hi with rfl | hi
    · exact ⟨a, List.mem_cons_self, one⟩
    · obtain ⟨b, hb, reads⟩ := all i hi
      exact ⟨b, List.mem_cons_of_mem _ hb, reads⟩

/-- **Every property of a model is judged here or none is**, each is read as the source writes it, no older reader has a
meaning for one of them, and the model has the form that the engine asks for (`chancy`). -/
theorem questions_reads {g m plan fs f as c js} (p : prepare g m = .ok (plan, fs)) (asks : answers g m = .ok (f, as))
    (old : readW g m = .ok c) (h : questions g m = .ok js) (some_ : js ≠ []) :
    f.clauses = [] ∧ (∀ a ∈ as, a.asked.unread = true) ∧ c.older.judged = [] ∧ c.judged = [] ∧
      ∃ env owner state, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧ chancy env plan m c.base = true ∧
        js.map (·.at_) = as.map (·.query.at_) ∧ ∀ j ∈ js, ∃ a ∈ as, j.Reads env state a.query := by
  unfold questions at h
  rw [asks, p, old] at h
  dsimp only at h
  split at h
  · rename_i free
    simp only [Bool.and_eq_true, List.isEmpty_iff, List.all_eq_true] at free
    split at h <;> try contradiction
    rename_i env defs owner s
    obtain ⟨reads, types⟩ := scene_reads s
    split at h <;> try contradiction
    rename_i state place
    split at h
    · rename_i form
      split at h
      · rename_i js' all
        cases h
        refine ⟨free.1.1.1, free.1.1.2, free.1.2, free.2, env, owner, state, reads, place, form, ?_⟩
        exact judged_reads types all
      · cases h
        exact (some_ rfl).elim
    · cases h
      exact (some_ rfl).elim
  · cases h
    exact (some_ rfl).elim

/-- No two of them have the same place. -/
theorem questions_distinct {g m js} (h : questions g m = .ok js) : (js.map (·.at_)).Nodup := by
  by_cases none : js = []
  · rw [none]; exact .nil
  · have h' := h
    unfold questions at h'
    split at h' <;> try contradiction
    rename_i c f as plan fs old asks p
    clear h'
    obtain ⟨_, _, _, _, _, _, _, _, _, _, places, _⟩ := questions_reads p asks old h none
    rw [places]
    have := queries_distinct (answers_fits p asks).1
    rwa [List.map_map] at this

/-- So a place names one of them. -/
theorem questions_unique {js : List JudgedQ} (h : (js.map (·.at_)).Nodup) {i j} (hi : i ∈ js) (hj : j ∈ js)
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

/-- A property that is not judged here neither holds nor fails here. -/
theorem unquestioned {g m c k} (h : readQ g m = .ok c) (none : ∀ j ∈ c.judged, j.at_ ≠ k) :
    (∀ scope qs, k ∈ qs → ¬ SafeQ g m scope qs) ∧ ∀ scope v, ¬ ViolationQ g m scope k v := by
  constructor
  · rintro scope qs mem ⟨d, hd, _, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨j, hj, e, _⟩ := holds k mem
    exact none j hj e
  · rintro scope v ⟨d, hd, _, j, hj, at_, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact none j hj at_

/-- One reachable state where the goal faults leaves the property without a proof and without a refutation. -/
theorem ProbContext.unanswered {c : ProbContext} {j v} (r : Reached c.base v) (no : ¬ j.Answers v) :
    ¬ c.Holds j ∧ ∀ w, ¬ c.Fails j w :=
  ⟨fun h => no (h.answers v r), fun _ h => no (h.answers v r)⟩

/-! ## Never both -/

/-- No property holds and fails: there are weights for the choices of every model. -/
theorem exclusiveQ {g m scope scope' qs k v} (safe : SafeQ g m scope qs) (mem : k ∈ qs) : ¬ ViolationQ g m scope' k v := by
  rintro ⟨d, hd, _, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, place', h⟩ := holds k mem
  cases questions_unique (questions_distinct (readQ_parts hc.1).2) hi hj (place.trans place'.symm)
  exact Question.apart (fun _ => Program.choices_live) (h.sat v bad.start) bad.never

end F0.V11
