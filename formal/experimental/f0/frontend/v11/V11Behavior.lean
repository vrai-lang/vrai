import V11FairRefine

/-!
# Properties and fair refinements under one fairness, with views

`V11Temporal` judges properties under a fairness without binders, and `V11FairRefine` expands the binders, but only for
requests. Here a model has one expansion, read whenever a property or a request needs it. Every judged property and
every judged request is about the same list of instances.

A clause may also watch a view: `weakly_fair(State::next, changes: fn(s: State) { s.x })`. As in the Rust lowering and
engine (`fairness_in` in `lower.rs`, `fair_predicates` in `properties.rs`):

- the action is enabled where one of its results has another value of the view than the present state. It is taken
  by a step to exactly such a result;
- the view is a function of one state, written in place. It sees no name of the binders around it;
- a view of a spec is about the states of the spec, so it is evaluated after the map.

The view is evaluated at the present state, whether or not the action has a result there, and at every result. If one
of these faults or has no value here, the action has no meaning at that state (`watch_changes`): it is neither enabled
nor disabled. Nothing holds then, and nothing fails: with a view, a failure asks for a meaning at every reachable
state too (`Sees`). Without a view a lasso stands by itself, as before.

Each property the older reader cannot judge gets a separate attempt with binders. A nonempty finite `all` conjoins its instances
and `exists` disjoins them. Each instance closes its state predicates over its own values. Recurring step predicates under
fair next can sometimes be read as recurring state predicates. For step safety, a change
of region can witness a bad departure. Other step predicates need the history semantics of `V11Two`.
A clause of the model without an instance says nothing, and the claim keeps the setting open for it.

This file is a part of the statement. What checks a certificate is in `V11BehaviorCert`, and nothing here may import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Clauses with a view -/

/-- A clause with the binders around it, and the view that it watches, if any. The view reads one state, and
nothing else. -/
structure Watched where
  family : Family
  view : Option Core

/-- The action and the view among the arguments of a clause, in either order. -/
def clauseArgs : List Arg → Option (Expr × Option Expr)
  | [.mk none a] => some (a, none)
  | [.mk none a, .mk (some c) w] | [.mk (some c) w, .mk none a] =>
    if c.text == "changes" then some (a, some w) else none
  | _ => none

/-- A view written in place. Its state is its only local. A type that is written for its value must be the one that
it has. -/
def viewBody (env : Env) (state : Nat) (x : Ident) (t ret : Option TypeExpr) (body : Expr) (s : Span) : M Core := do
  if let some t := t then
    unless sameTy depth (← typeOf env depth t) (.data state) do no "a view of one state" s
  let (c, u) ← (elaborator elabFuel env).inf [(x.text, .data state)] none body
  if let some r := ret then
    unless sameTy depth (← typeOf env depth r) u do no "a view of one state" s
  pure c

def viewAt (env : Env) (state : Nat) (owner : String) : Expr → M Core
  | .mk (.closure [.mk x t _] body) s => viewBody { env with owner } state x (some t) none body s
  | .mk (.lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body) s => viewBody { env with owner } state x t ret body s
  | .mk _ s => no "a view of one state" s

/-- `families` with views. -/
def watchedIn (env : Env) (state : Nat) : Nat → Nat → String → Locals → List String → List Core → Expr →
    M (List Watched)
  | 0, _, _, _, _, _, _ => .error .fuel
  | n + 1, d, owner, ls, names, ds, .mk k s =>
    if Nat.blt namedDepth d then no "a fairness that refers to itself" s else
    match k with
    | .seq es => do pure (← es.mapM (watchedIn env state n d owner ls names ds)).flatten
    | .quant .all bs (.mk [] e _) => do
      let (more, doms, ls) ← domainsOf { env with owner } ls bs
      watchedIn env state n d owner ls (names ++ more) (ds ++ doms) e
    | .path p => match formulaAt env "Fairness" p with
      | some (o, e) => watchedIn env state n (d + 1) o (hidden ls) names ds e
      | none => no "a function to Fairness" s
    | .call (.mk (.path p) _) args => match p.segments, clauseArgs args, args with
      | [f], some (a, w), _ => do
        let view ← match w with
          | none => pure none
          | some w => do pure (some (← viewAt env state owner w))
        if f.text == "weakly_fair" then do pure [⟨⟨false, names, ds, ← bodyOf env state owner ls a⟩, view⟩] else
        if f.text == "strongly_fair" then do pure [⟨⟨true, names, ds, ← bodyOf env state owner ls a⟩, view⟩] else
        no "fairness" s
      | _, _, [] => match formulaAt env "Fairness" p with
        | some (o, e) => watchedIn env state n (d + 1) o (hidden ls) names ds e
        | none => no "a function to Fairness" s
      | _, _, _ => no "fairness" s
    | _ => no "fairness" s

/-- The action `body`, but only its results with another value of the view than the present state. The view is function
`g`. The present state is looked at as if it were a result too, so that the view is evaluated there in any case. It
never remains, since it has its own value. -/
def watch (g : Nat) (body : Act) : Act :=
  .bind (.arms [.ret (.var 0), body])
    (.require (.op .ne [.call g [.var 0], .call g [.var 1]]) (.ret (.var 0)))

/-- The clauses as those of `V11FairRefine`. The functions of their views begin at `g`. -/
def closedFrom : Nat → List Watched → List Family
  | _, [] => []
  | g, w :: ws => match w.view with
    | none => w.family :: closedFrom g ws
    | some _ => { w.family with body := watch g w.family.body } :: closedFrom (g + 1) ws

def viewsOf (ws : List Watched) : List Core := ws.filterMap (·.view)

/-- What a clause, its domains and its view reach in the declarations. -/
def Watched.roots (w : Watched) : List Entry := w.family.roots ++ w.view.toList.flatMap (coreCalls budget)

/-- A fairness without binders, and which of the clauses of the source watch a view. -/
structure Reading where
  expansion : Expansion
  views : List Occurrence

def Reading.none : Reading := ⟨.none, []⟩

def watchingAt (position : Nat) (ws : List Watched) : List Occurrence :=
  (ws.zipIdx.filter (·.1.view.isSome)).map (⟨position, ·.2⟩)

/-- The declarations that the clauses reach, with the views at the end. -/
def viewTable (t : Prog) (defs : Defs) (ws : List Watched) : Prog := { t with funcs := t.funcs ++ viewsOf ws, defs }

/-- The fairness that a setting says, with its position, or none. This is the one expansion of a model, and of a
spec. -/
def readingOf (env : Env) (defs : Defs) (state : Nat) : Option (Nat × Expr) → M Reading
  | .none => pure .none
  | some (position, e) => do
    let ws ← watchedIn env state elabFuel 0 "" [] [] [] e
    let t ← link env (ws.flatMap Watched.roots)
    let fs := closedFrom t.funcs.length ws
    let is ← instancesFrom (viewTable t defs ws) position 0 fs
    pure ⟨expansionOn (viewTable t defs ws) position fs is, watchingAt position ws⟩

/-- `x` has the clauses that the setting says, for the values that its domains have, with their views. -/
def Reading.Reads (x : Reading) (env : Env) (state : Nat) : Option (Nat × Expr) → Prop
  | .none => x = .none
  | some (position, e) => ∃ ws defs t, watchedIn env state elabFuel 0 "" [] [] [] e = .ok ws ∧
      defsOf env = .ok defs ∧ link env (ws.flatMap Watched.roots) = .ok t ∧
      instancesFrom (viewTable t defs ws) position 0 (closedFrom t.funcs.length ws) = .ok x.expansion.instances ∧
      x = ⟨expansionOn (viewTable t defs ws) position (closedFrom t.funcs.length ws) x.expansion.instances,
        watchingAt position ws⟩

theorem readingOf_reads {env defs state set x} (types : defsOf env = .ok defs)
    (h : readingOf env defs state set = .ok x) : x.Reads env state set := by
  unfold readingOf at h
  split at h
  · cases h
    exact (rfl : Reading.none = .none)
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i ws read
    split at h <;> try contradiction
    rename_i t linked
    split at h <;> try contradiction
    rename_i is all
    cases h
    exact ⟨ws, defs, t, read, types, linked, all, rfl⟩

theorem same_refl {v : V} : v.same v = true := same_iff.mpr rfl

/-! ### What a view says -/

/-- The value of view `g` at a state. -/
def seenBy (p : Prog) (g : Nat) (v : V) : Res V := match nth p.funcs g with
  | some view => eval p (budget - 6) [v] view
  | none => .gap (.frame "function")

def differs (p : Prog) (g : Nat) (old w : V) : Bool := match seenBy p g w with
  | .ok x => !x.same old
  | _ => false

/-- What becomes of one result. -/
def lookAt (p : Prog) (g : Nat) (v w : V) : Run := match seenBy p g w with
  | .gap e => .gap e
  | .fault => .done [] true
  | .ok x => match seenBy p g v with
    | .gap e => .gap e
    | .fault => .done [] true
    | .ok old => if x.same old then .done [] false else .done [w] false

theorem run_look {p : Prog} {g v w} {us : List V} :
    run p (budget - 3) (w :: v :: us) (.require (.op .ne [.call g [.var 0], .call g [.var 1]]) (.ret (.var 0))) =
      lookAt p g v w := by
  have call : ∀ {env : List V} {i u}, nth env i = some u →
      (interp p (budget - 7 + 2)).ev env (.call g [.var i]) = seenBy p g u := by
    intro env i u at_
    have here : (interp p (budget - 7 + 1)).ev env (.var i) = .ok u := by
      show evLocal env i = _
      simp only [evLocal, at_]
    have one : evals ((interp p (budget - 7 + 1)).ev env) [.var i] = .ok [u] := by simp only [evals, here]
    have two : (interp p (budget - 7 + 2)).ev env (.call g [.var i]) = evCall p (interp p (budget - 7 + 1)).ev env g [.var i] := rfl
    rw [two]
    unfold evCall seenBy
    rw [one]
    rfl
  have cond : (interp p (budget - 7 + 3)).ev (w :: v :: us) (.op .ne [.call g [.var 0], .call g [.var 1]]) =
      (evals ((interp p (budget - 7 + 2)).ev (w :: v :: us)) [.call g [.var 0], .call g [.var 1]]).bind (apply .ne) := rfl
  have whole : run p (budget - 3) (w :: v :: us)
      (.require (.op .ne [.call g [.var 0], .call g [.var 1]]) (.ret (.var 0))) =
      onBool ((interp p (budget - 7 + 3)).ev (w :: v :: us) (.op .ne [.call g [.var 0], .call g [.var 1]]))
        (fun _ => .done [w] false) (fun _ => .done [] false) (.done [] true) .gap := rfl
  rw [whole, cond]
  simp only [evals]
  rw [call (u := w) rfl, call (u := v) rfl]
  unfold lookAt
  cases seenBy p g w <;> try rfl
  rename_i x
  cases seenBy p g v <;> try rfl
  rename_i old
  show onBool (.ok (.bool (!x.same old))) (fun _ => Run.done [w] false) (fun _ => .done [] false) (.done [] true) .gap =
    if x.same old then .done [] false else .done [w] false
  cases x.same old <;> rfl

/-- What a view leaves of the results `rs`, once the present state has a value. -/
theorem look_whole {p : Prog} {g v old} (here : seenBy p g v = .ok old) : ∀ {rs ws f},
    runs (lookAt p g v) rs = .done ws f → (f = false ↔ ∀ r ∈ rs, ∃ x, seenBy p g r = .ok x) ∧
      (f = false → ws = rs.filter (differs p g old))
  | [], ws, f, h => by cases h; simp
  | r :: rs, ws, f, h => by
    unfold runs at h
    cases more : runs (lookAt p g v) rs with
    | gap e =>
      rw [more] at h
      cases one : lookAt p g v r <;> rw [one] at h <;> cases h
    | done us f' =>
      obtain ⟨ih, same⟩ := look_whole here more
      rw [more] at h
      unfold lookAt at h
      rw [here] at h
      cases at_ : seenBy p g r with
      | gap e => rw [at_] at h; cases h
      | fault =>
        rw [at_] at h
        cases h
        simp [at_]
      | ok x =>
        rw [at_] at h
        dsimp only at h
        have d : differs p g old r = !x.same old := by simp only [differs, at_]
        cases eq : x.same old <;> rw [eq] at h d <;> cases h <;>
          simp only [Bool.false_or, List.mem_cons, forall_eq_or_imp, at_, Res.ok.injEq, exists_eq', true_and,
            List.filter_cons, d] <;> exact ⟨ih, fun e => by simp [same e]⟩

theorem look_done {p : Prog} {g v} : ∀ {rs}, (∀ r ∈ rs, ∃ x, seenBy p g r = .ok x) → (∃ x, seenBy p g v = .ok x) →
    ∃ ws, runs (lookAt p g v) rs = .done ws false
  | [], _, _ => ⟨[], rfl⟩
  | r :: rs, h, here => by
    obtain ⟨ws, more⟩ := look_done (fun x hx => h x (List.mem_cons_of_mem _ hx)) here
    obtain ⟨x, one⟩ := h r List.mem_cons_self
    obtain ⟨old, at_⟩ := here
    have step : lookAt p g v r = if x.same old then .done [] false else .done [r] false := by
      simp only [lookAt, one, at_]
    unfold runs
    rw [more, step]
    split <;> exact ⟨_, rfl⟩

/-- The results of an action, for the values `us` of the binders, before its view is asked. -/
def Family.results (f : Family) (p : Prog) (us : List V) (v : V) : Res (List V) :=
  (run p (budget - 4) (v :: us) f.body).whole

/-- **What a clause with a view asks of a state.** It has a meaning exactly if the action has, and the view has a value
at the state and at every result, and then what counts are the results with another value. A fault or a gap of the
view is never read as "disabled". -/
theorem watch_changes {f : Family} {p : Prog} {g us v ws} :
    ({ f with body := watch g f.body } : Family).changes p us v = .ok ws ↔
      ∃ rs old, f.results p us v = .ok rs ∧ seenBy p g v = .ok old ∧ (∀ r ∈ rs, ∃ x, seenBy p g r = .ok x) ∧
        ws = rs.filter (differs p g old) := by
  have shape : run p (budget - 2) (v :: us) (watch g f.body) =
      rnBind (interp p (budget - 3)).rn (v :: us)
        (.require (.op .ne [.call g [.var 0], .call g [.var 1]]) (.ret (.var 0)))
        (Run.join (.done [v] false) (Run.join (run p (budget - 4) (v :: us) f.body) (.done [] false))) := rfl
  unfold Family.changes Family.results
  dsimp only
  rw [shape]
  cases body : run p (budget - 4) (v :: us) f.body with
  | gap e =>
    constructor
    · intro h; cases h
    · rintro ⟨_, _, h, _⟩; cases h
  | done rs bad =>
    simp only [Run.join, List.append_nil, List.singleton_append, Bool.or_false, Bool.false_or, rnBind]
    rw [show (fun w => (interp p (budget - 3)).rn (w :: v :: us) _) = lookAt p g v from funext fun w => run_look]
    cases looks : runs (lookAt p g v) (v :: rs) with
    | gap e =>
      constructor
      · intro h; cases h
      · rintro ⟨rs', old, h, here, all, _⟩
        cases bad <;> cases h
        obtain ⟨_, e'⟩ := look_done (List.forall_mem_cons.mpr ⟨⟨old, here⟩, all⟩) ⟨old, here⟩
        rw [looks] at e'
        cases e'
    | done us' f' =>
      have key : ∀ {old}, seenBy p g v = .ok old → f' = false →
          (∀ r ∈ rs, ∃ x, seenBy p g r = .ok x) ∧ us' = rs.filter (differs p g old) := by
        intro old here e
        obtain ⟨all, same⟩ := look_whole here looks
        refine ⟨(List.forall_mem_cons.mp (all.mp e)).2, ?_⟩
        rw [same e, List.filter_cons]
        simp [differs, here, same_refl]
      have apart : ∀ {old}, seenBy p g v = .ok old →
          (rs.filter (differs p g old)).filter (!v.same ·) = rs.filter (differs p g old) := by
        intro old here
        refine List.filter_eq_self.mpr fun r hr => ?_
        have := (List.mem_filter.mp hr).2
        cases eq : v.same r with
        | false => rfl
        | true =>
          cases same_iff.mp eq
          simp [differs, here, same_refl] at this
      constructor
      · intro h
        cases bad <;> cases f' <;> simp only [Run.whole, List.nil_append, Bool.or_false,
          Bool.or_true, Res.ok.injEq, reduceCtorEq] at h
        have here : ∃ old, seenBy p g v = .ok old := by
          unfold runs lookAt at looks
          cases at_ : seenBy p g v with
          | ok old => exact ⟨old, rfl⟩
          | fault =>
            rw [at_] at looks
            cases more : runs (lookAt p g v) rs <;> unfold lookAt at more <;> rw [at_] at more <;>
                rw [more] at looks <;>
              cases looks
          | gap e => rw [at_] at looks; cases looks
        obtain ⟨old, here⟩ := here
        obtain ⟨all, same⟩ := key here rfl
        exact ⟨rs, old, rfl, here, all, by rw [← h, same, apart here]⟩
      · rintro ⟨rs', old, h, here, all, rfl⟩
        cases bad <;> cases h
        have fine : f' = false := (look_whole here looks).1.mpr (List.forall_mem_cons.mpr ⟨⟨old, here⟩, all⟩)
        obtain ⟨_, same⟩ := key here fine
        subst fine
        simp only [Run.whole, List.nil_append, Bool.or_false]
        rw [same, apart here]

/-! ### The expansion says what the source says -/

/-- `expansion_exact` for any table: a run keeps the instances exactly if it keeps each clause for every choice of
values. -/
theorem expansionOn_exact {t position fs is σ} (all : instancesFrom t position 0 fs = .ok is) :
    (expansionOn t position fs is).fairness.Fair σ ↔ ∀ f ∈ fs, ∀ us, Valued t f.domains [] us →
      KeepsBy f.strong (f.changes (expansionOn t position fs is).table us) σ := by
  constructor
  · intro fair f hf us k
    obtain ⟨c, at_⟩ := List.getElem?_of_mem hf
    have mem := (instancesFrom_mem all _).mpr ⟨c, f, us, at_, k, rfl⟩
    obtain ⟨j, place⟩ := List.getElem?_of_mem mem
    have := Fairness.keeps_by.mp (fair _ (mem_clausesFrom.mpr ⟨j, _, place, rfl⟩))
    rw [show Fairness.changes _ _ = _ from funext fun v =>
      expansionOn_changes (v := v) (f := f) place (by simpa using at_)] at this
    simpa using this
  · intro keeps k hk
    obtain ⟨j, i, place, rfl⟩ := mem_clausesFrom.mp hk
    obtain ⟨c, f, us, at_, k, rfl⟩ := (instancesFrom_mem all _).mp (List.mem_of_getElem? place)
    replace place : is[j]? = _ := place
    refine Fairness.keeps_by.mpr ?_
    rw [show Fairness.changes _ _ = _ from funext fun v =>
      expansionOn_changes (v := v) (f := f) place (by simpa using at_)]
    simpa using keeps f (List.mem_of_getElem? at_) us k

/-- `f` is the clause `w` on the table `p`. With a view it has only the results that `watch_changes` says, for the
function that the view is. -/
def Watched.Is (w : Watched) (p : Prog) (f : Family) : Prop :=
  match w.view with
  | none => f = w.family
  | some view => ∃ g, nth p.funcs g = some view ∧ f = { w.family with body := watch g w.family.body }

/-- The clauses of the source and those that are run, one for one. -/
inductive Alike (p : Prog) : List Watched → List Family → Prop where
  | nil : Alike p [] []
  | cons {w f ws fs} : w.Is p f → Alike p ws fs → Alike p (w :: ws) (f :: fs)

theorem closedFrom_is {p : Prog} : ∀ {ws : List Watched} {g}, (∀ i view, (viewsOf ws)[i]? = some view →
    p.funcs[g + i]? = some view) → Alike p ws (closedFrom g ws)
  | [], _, _ => .nil
  | ⟨f, none⟩ :: ws, g, h => .cons rfl (closedFrom_is h)
  | ⟨f, some view⟩ :: ws, g, h => by
    refine .cons ⟨g, by rw [nth_get]; exact h 0 view rfl, rfl⟩ (closedFrom_is fun i w at_ => ?_)
    have := h (i + 1) w (by simpa [viewsOf] using at_)
    rwa [show g + 1 + i = g + (i + 1) by omega]

/-- **The one expansion is exact.** It is fair on a run exactly if the run keeps every clause that the source writes,
in its order, for every choice of values from the domains of its binders, with the view of the clause. -/
theorem reading_exact {x : Reading} {env state position e σ} (h : x.Reads env state (some (position, e))) :
    ∃ ws fs t, watchedIn env state elabFuel 0 "" [] [] [] e = .ok ws ∧
      Alike x.expansion.table ws fs ∧ (x.expansion.fairness.Fair σ ↔
        ∀ f ∈ fs, ∀ us, Valued t f.domains [] us → KeepsBy f.strong (f.changes x.expansion.table us) σ) := by
  obtain ⟨ws, defs, t, read, _, _, all, same⟩ := h
  generalize x.expansion.instances = is at all same
  subst same
  refine ⟨ws, _, viewTable t defs ws, read, closedFrom_is fun i view at_ => ?_, expansionOn_exact all⟩
  show (t.funcs ++ viewsOf ws)[t.funcs.length + i]? = _
  rw [List.getElem?_append_right (by omega)]
  simpa using at_

/-! ## Requests -/

/-- A judged request whose spec states a fairness, and the clauses of the spec that watch a view. -/
structure Goal where
  fair : FairRefined
  views : List Occurrence

abbrev Goal.refined (f : Goal) : Refined := f.fair.refined
abbrev Goal.goals (f : Goal) : Expansion := f.fair.goals

/-- `fairOf`, with the views of the spec. -/
def goalOf (env : Env) (defs : Defs) (owner : String) (q : Request) : M Goal :=
  match entryPoints env owner q with
  | .error w => .error w
  | .ok (map, init, next, image) => match link env (rootsOf map init next) with
    | .error w => .error w
    | .ok p => match readingOf env defs image (fairSetting q.pending.target) with
      | .error w => .error w
      | .ok x => .ok ⟨⟨⟨q.at_, { p with defs }, map, init, next, image⟩, x.expansion⟩, x.views⟩

/-- A request with what becomes of it, as `Row`. -/
structure Due where
  request : Request
  owed : Owed
  plain : Option Refined
  goal : Option Goal

def Due.brief (r : Due) : Occurrence × Owed := (r.request.at_, r.owed)
def Due.runs (r : Due) : Option Refined := r.plain.or (r.goal.map (·.refined))

def dueWith (fair : Request → Due) (x : Obligation × Option Refined) : Due :=
  if x.1.standing = .fair then fair x.1.request else ⟨x.1.request, .plain x.1.standing, x.2, none⟩

def closedDue (w : Owed) (q : Request) : Due := ⟨q, w, none, none⟩

def judgedDue (env : Env) (defs : Defs) (owner : String) (q : Request) : Due :=
  match goalOf env defs owner q with
  | .error w => closedDue (.unsupported w) q
  | .ok f => if f.goals.vacant.isEmpty then ⟨q, .selected f.goals.instances, none, some f⟩ else
    closedDue (.vacant f.goals.vacant) q

/-! ## Reading a model -/

/-! ## Temporal properties with finite binders -/

/-- Give the same formula a new label for each atom. -/
def Form.mapAtoms {α β} (f : α → β) : Form α → Form β
  | .atom i => .atom (f i)
  | .not p => .not (p.mapAtoms f)
  | .and p q => .and (p.mapAtoms f) (q.mapAtoms f)
  | .or p q => .or (p.mapAtoms f) (q.mapAtoms f)
  | .implies p q => .implies (p.mapAtoms f) (q.mapAtoms f)
  | .always p => .always (p.mapAtoms f)
  | .eventually p => .eventually (p.mapAtoms f)
  | .leadsTo p q => .leadsTo (p.mapAtoms f) (q.mapAtoms f)

/-- Each wrapper passes the outermost value first and the state last, so the body sees the state at local 0 and
the innermost value at local 1. No step predicate is a state predicate, including on a stutter. -/
def boundFormula (env : Env) (defs : Defs) (state : Nat) (e : Expr) : Option (Prog × Form Nat) := do
  let (f, atoms) ← (propertyTwo env defs state e).toOption
  guard (atoms.any (!·.values.isEmpty) && atoms.all (·.still.isNone))
  let t ← (link env (atoms.flatMap fun a => coreCalls budget a.core)).toOption
  let bodies := t.funcs ++ atoms.map (·.core)
  let entries := atoms.zipIdx.map fun (a, i) =>
    Core.call (t.funcs.length + i) (a.values.reverse.map .lit ++ [.var 0])
  return ({ t with funcs := bodies ++ entries, defs }, f.mapAtoms (bodies.length + ·))

/-- A fairness operator used as a formula, directly or through zero-argument Temporal
functions. Leave views, binders, other operators and composite fairness settings alone. -/
def requestedClause (env : Env) (state : Nat) : Nat → Nat → Expr → Option Clause
  | 0, _, _ => none
  | fuel + 1, d, e => do
    guard (d ≤ namedDepth)
    let named := fun p => do
      let (_, body) ← formulaAt env "Temporal" p
      requestedClause env state fuel (d + 1) body
    match e with
    | .mk (.path p) _ | .mk (.call (.mk (.path p) _) []) _ => named p
    | .mk (.block (.mk [] body _)) _ => requestedClause env state fuel d body
    | .mk (.call _ [_]) _ =>
      let [k] ← (clauses env state fuel d e).toOption | none
      return k
    | _ => none

/-- Restrict the action to its changing results, just as in Fairness.changes. -/
def changingResults (a : Nat) : Act :=
  .bind (.call a [.var 0]) (.require (.op .ne [.var 1, .var 0]) (.ret (.var 0)))

/-- Return whether a changing result is absent. If one can be followed by another
change of the model, return a gap. Both a proof and a lasso require a Boolean. -/
def finishingAtom (a step : Nat) : Core :=
  .ite (.enabled (.bind (changingResults a) (changingResults step))) .unused
    (.ite (.enabled (changingResults a)) (.lit (.bool false)) (.lit (.bool true)))

/-- An action that finishes a run cannot be taken infinitely often. Strong fairness
requires that it eventually stay disabled. Weak fairness requires recurring disabled states.
Use the loaded model's table so the second action is exactly its selected next. -/
def finishingFormula (plan : Plan) (m : String) (env : Env) (state : Nat) (e : Expr) :
    Option (Prog × Form Nat) := do
  let k ← requestedClause env state elabFuel 0 e
  let .ok p := load plan m | none
  let some a := nth p.prog.acts k.act | none
  if let .unused := a then none else
    let i := p.prog.funcs.length
    let t := { p.prog with funcs := p.prog.funcs ++ [finishingAtom k.act p.next] }
    let f := if k.strong then Form.eventually (.always (.atom i)) else .always (.eventually (.atom i))
    return (t, f)

/-- Gate only the fallback for finishing actions. Ordinary and independently expanded queries always go first. -/
def expandQueries (env : Env) (defs : Defs) (state : Nat) (fair : Option (Nat × Expr)) (qs : List Query) : Bool :=
  (fairnessOf env defs state fair).toOption.isNone || !(qs.map (answerTo env defs state)).any (·.judged.isSome)

/-- Weak fairness asks for infinitely many disabled states or infinitely many changing steps.
If each change disables the action, the second implies the first. Check that premise at the
state itself. Two consecutive changes produce an evaluator gap (.unused), never a Boolean.
Both a proof and a counterexample require a Boolean at every state they use. See weakAtom_keeps. -/
def weakAtom (a : Nat) : Core :=
  .ite (.enabled (.bind (changingResults a) (changingResults a))) .unused
    (.ite (.enabled (changingResults a)) (.lit (.bool false)) (.lit (.bool true)))

/-- Expand the property separately from the model's assumptions. Each instance must meet
its own recurrence obligation. No empty family, strong clause or change of view here. -/
def weakFormula (env : Env) (defs : Defs) (state : Nat) (q : Query) : Option (Prog × Form Nat) := do
  let x ← (expansionOf env defs state (some (q.at_.position, q.written))).toOption
  let cs := x.fairness.clauses
  guard (x.vacant.isEmpty && cs.all (!·.strong))
  let checks := cs.map fun k => weakAtom k.act
  let first :: rest := checks.zipIdx.map (fun (_, i) =>
    Form.always (.eventually (.atom (x.table.funcs.length + i)))) | none
  return ({ x.table with funcs := x.table.funcs ++ checks }, rest.foldl Form.and first)

/-- Every change leaves the start or returns to it, and neither side can get stuck.
Inspect the linked next action, dropping explicit stutters just as fairness does. -/
def returnsToStart (p : Program) (start : V) : Bool :=
  let k : Clause := ⟨false, p.next⟩
  let f : Fairness := ⟨p.prog, [k]⟩
  match f.changes k start with
  | .ok ws => !ws.isEmpty && ws.all fun w =>
    match f.changes k w with
    | .ok vs => !vs.isEmpty && vs.all (·.same start)
    | _ => false
  | _ => false

/-- For a single request for weak fairness of next, recurring visits to both
sides of this partition mean infinitely many changes. The model's fairness
assumptions play no part in deciding whether to use this translation. -/
def returningFormula (plan : Plan) (m : String) (env : Env) (state : Nat) (e : Expr) :
    Option (Prog × Form Nat) := do
  let .ok [⟨false, a⟩] := clauses env state elabFuel 0 e | none
  let .ok p := load plan m | none
  let [v] := p.starts | none
  guard (a == p.next && returnsToStart p v)
  let i := p.prog.funcs.length
  let t := { p.prog with funcs := p.prog.funcs ++ [.op .eq [.var 0, .lit v]] }
  return (t, .and (.always (.eventually (.atom i))) (.always (.eventually (.not (.atom i)))))

/-- The state marks a possible matching change, provided no other change disagrees.
An explicit self-loop, like an implicit stutter, never witnesses a step under
eventually. Enabled checks every branch and propagates evaluation failures. -/
def recurringStepAtom (next predicate : Nat) (values : List V) : Core :=
  let test := Core.call predicate (values.reverse.map .lit ++ [.var 1, .var 0])
  let existsChange := fun c => Core.enabled (.bind (changingResults next) (.require c (.ret (.var 0))))
  .ite (existsChange test)
    (.ite (existsChange (.op .not [test])) .unused (.lit (.bool true)))
    (.lit (.bool false))

/-- For a fair next action, a marked state cannot stutter forever. Every
departure from it matches, so recurring marks and recurring matching steps
are equivalent (recurringStep_iff). No other temporal nesting has this rule. -/
def recurringSteps (plan : Plan) (m : String) (env : Env) (defs : Defs) (state : Nat) (e : Expr) :
    Option (Prog × Form Nat) := do
  let (f, atoms) ← (propertyTwo env defs state e).toOption
  guard (atoms.all (·.still == some false))
  guard (f.conjuncts.all fun | .always (.eventually (.atom _)) => true | _ => false)
  let .ok p := load plan m | none
  let fair ← (leftOut plan "fairness").toOption
  let assumptions ← (fairnessOf env defs state fair).toOption
  guard (assumptions.clauses.any (·.act == p.next))
  let t ← (link env ((true, p.next) :: atoms.flatMap fun a => coreCalls budget a.core)).toOption
  let bodies := t.funcs ++ atoms.map (·.core)
  let entries := atoms.zipIdx.map fun (a, i) => recurringStepAtom p.next (t.funcs.length + i) a.values
  return ({ t with funcs := bodies ++ entries, defs }, f.mapAtoms (bodies.length + ·))

/-- Mark a state with a failing exit only if every changing exit fails and
crosses the partition. Otherwise the next state of a behavior matters and
a state mark cannot identify the violation. Both proof and lasso require
Boolean answers, including at the last state of a stuttering lasso. -/
def badDeparture (next predicate : Nat) (values : List V) (start : V) : Core :=
  let test := Core.call predicate (values.reverse.map .lit ++ [.var 1, .var 0])
  let exits := fun c => Core.enabled (.bind (changingResults next) (.require c (.ret (.var 0))))
  let inside := fun i => Core.op .eq [.var i, .lit start]
  let ambiguous := Core.ite test (.lit (.bool true)) (.op .eq [inside 1, inside 0])
  .ite (exits (.op .not [test]))
    (.ite (exits ambiguous) .unused (.lit (.bool true)))
    (.lit (.bool false))

/-- From a marked state a safe behavior can only stutter. Testing just
the mark would incorrectly refute a behavior that never leaves. -/
def stayOnSide (bad side : Nat) : Form Nat :=
  .always (.implies (.atom bad)
    (.and (.implies (.atom side) (.always (.atom side)))
          (.implies (.not (.atom side)) (.always (.not (.atom side))))))

/-- Only a root always over a step predicate. The unique start gives a
partition without enumerating states. No fairness premise can remove a bad
edge from the safety question. See stayOnSide_iff. -/
def stepSafety (plan : Plan) (m : String) (env : Env) (defs : Defs) (state : Nat) (e : Expr) :
    Option (Prog × Form Nat) := do
  let (.always (.atom 0), [a]) ← (propertyTwo env defs state e).toOption | none
  guard (a.still == some true)
  let .ok none := leftOut plan "fairness" | none
  let .ok p := load plan m | none
  let [start] := p.starts | none
  let t ← (link env ((true, p.next) :: coreCalls budget a.core)).toOption
  let i := t.funcs.length
  let bad := badDeparture p.next i a.values start
  let side := Core.op .eq [.var 0, .lit start]
  return ({ t with funcs := t.funcs ++ [a.core, bad, side], defs }, stayOnSide (i + 1) (i + 2))

def expandedFormula (plan : Plan) (m : String) (env : Env) (defs : Defs) (state : Nat) (q : Query) :
    Option (Prog × Form Nat) :=
  boundFormula env defs state q.written <|> returningFormula plan m env state q.written <|>
    weakFormula env defs state q <|> recurringSteps plan m env defs state q.written <|>
    stepSafety plan m env defs state q.written

def expandedProperty (plan : Plan) (m : String) (env : Env) (defs : Defs) (state : Nat) (more : Bool) (q : Query) :
    Option (Prog × Form Nat) :=
  expandedFormula plan m env defs state q <|> if more then finishingFormula plan m env state q.written else none

/-- Keep each ordinary answer. A neighboring formula cannot prevent a finite expansion here. -/
def answerB (plan : Plan) (m : String) (env : Env) (defs : Defs) (state : Nat) (more : Bool) (q : Query) : Answer :=
  match judgedOfT env defs state q with
  | .ok j => ⟨q, .selected j.form.parts, some j⟩
  | .error w => match expandedProperty plan m env defs state more q with
    | some (t, f) => ⟨q, .selected f.parts, some ⟨q.at_, t, f⟩⟩
    | none => ⟨q, .unsupported w, none⟩

theorem answerB_query {plan m env defs state more q} : (answerB plan m env defs state more q).query = q := by
  unfold answerB
  split
  · rfl
  · split <;> rfl

/-- The one fairness of a model, every property, and every request, each with what becomes of it. -/
structure Behaviors where
  model : Reading
  answers : List Answer
  dues : List Due

/-- The fairness is read if a property **or** a request needs it, once for all of them. -/
def behaviors (g : Graph) (m : String) : Except Refusal Behaviors :=
  match placed g m .finite with
  | .error e => .error e
  | .ok xs => match prepare g m with
    | .error e => .error (.admission e)
    | .ok (plan, fs) => match queries plan, leftOut plan "fairness", leftOut plan "symmetry" with
      | .error e, _, _ | _, .error e, _ | _, _, .error e => .error (.admission e)
      | .ok qs, .ok fair, .ok symmetry =>
        let open_ := fun (a : AskedT) (w : Owed) =>
            Behaviors.mk .none (qs.map (⟨·, a, .none⟩)) (xs.map (dueWith (closedDue w)))
        if qs.isEmpty && xs.all (fun x => x.1.standing ≠ .fair) then .ok (open_ .constrained .constrained) else
        if !fs.isEmpty then .ok (open_ .constrained .constrained) else
        if symmetry.isSome then .ok (open_ .reduced .reduced) else
        match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match declAt env owner with
          | none => .error (.gap (.name owner))
          | some state => match readingOf env defs state fair with
            | .error w => .ok (open_ (.unfair w) (.unfair w))
            | .ok x => .ok ⟨x, qs.map (answerB plan m env defs state (expandQueries env defs state fair qs)),
                xs.map (dueWith (judgedDue env defs owner))⟩

structure BehaviorContext where
  /-- What `readR` gives by the finite route. It alone decides the states, the steps and the plain requests. -/
  refined : RefineContext
  /-- The fairness of the model, for every property and every request below. -/
  model : Reading
  asks : List (Occurrence × AskedT)
  judged : List JudgedT
  owes : List (Occurrence × Owed)
  /-- What every judged request runs, a fair one too, in source order. -/
  all : List Refined
  goals : List Goal

/-- The entry point for a model whose properties and fair requests are judged together. -/
def readB (g : Graph) (m : String) : Except Refusal BehaviorContext :=
  match readR g m .finite with
  | .error e => .error e
  | .ok c => match behaviors g m with
    | .error e => .error e
    | .ok b => .ok ⟨c, b.model, b.answers.map (·.brief), b.answers.filterMap (·.judged), b.dues.map (·.brief),
      b.dues.filterMap (·.runs), b.dues.filterMap (·.goal)⟩

abbrev BehaviorContext.program (c : BehaviorContext) : Program := c.refined.steps.context.base

/-- The properties, under the fairness of the model, as `V11Temporal` has them. -/
def BehaviorContext.temporal (c : BehaviorContext) : TemporalContext :=
  ⟨c.refined, c.model.expansion.fairness, c.asks, c.judged⟩

/-- The requests, under the same fairness, as `V11FairRefine` has them. -/
def BehaviorContext.fair (c : BehaviorContext) : FairContext :=
  ⟨c.refined, c.model.expansion, c.owes, c.all, c.goals.map (·.fair)⟩

/-! ## The certified statements -/

/-- If a clause of the model watches a view, every action and every view of its fairness has a meaning at every
reachable state and at every result there. A failure asks for this as well, so that a view that faults somewhere is
no verdict of any kind. Without a view nothing more is asked. -/
def BehaviorContext.Sees (c : BehaviorContext) : Prop :=
  c.model.views ≠ [] → ∀ v, Reached c.program v → c.model.expansion.fairness.Answers v

/-- The same for the spec of a request, at the image of every reachable state. -/
def Goal.Sees (f : Goal) (c : BehaviorContext) : Prop :=
  f.views ≠ [] → ∀ v, Reached c.program v → ∃ a, f.refined.imageOf v = .ok a ∧ f.goals.fairness.Answers a

def BoundB (g : Graph) (m : String) (scope : Coverage) (c : BehaviorContext) : Prop :=
  readB g m = .ok c ∧ c.program.scope = scope

/-- `SafeR`, the properties `ps` hold, and so do the fair requests `ks`, all under one fairness of the model. -/
def SafeB (g : Graph) (m : String) (scope : Coverage) (ps ks : List Occurrence) : Prop :=
  ∃ c, BoundB g m scope c ∧ c.refined.Safe ∧ (∀ k ∈ ps, ∃ j ∈ c.judged, j.at_ = k ∧ c.temporal.Holds j) ∧
    ∀ k ∈ ks, ∃ f ∈ c.goals, f.refined.at_ = k ∧ c.fair.Holds f.fair

/-- The property at `k` fails on the behavior of a lasso. -/
def ViolationB (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (l : Loop V) : Prop :=
  ∃ c, BoundB g m scope c ∧ c.Sees ∧ ∃ j ∈ c.judged, j.at_ = k ∧ c.temporal.Refutes j l.run

/-- The behavior of a lasso does not keep instance `i` of the fairness that request `k` asks for. -/
def BrokenB (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (i : Nat) (l : Loop V) : Prop :=
  ∃ c, BoundB g m scope c ∧ c.Sees ∧ ∃ f ∈ c.goals, f.refined.at_ = k ∧ f.Sees c ∧
    ∃ x, f.goals.fairness.clauses[i]? = some x ∧ c.fair.Refutes f.fair x l.run

/-- A start or a step fails, for the first judged request that says no. -/
def UnsafeB (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : RefineFailure) : Prop :=
  ∃ c, BoundB g m scope c ∧ c.fair.whole.Violation tr f

/-! ## The older semantics is unchanged -/

theorem readB_parts {g m c} (h : readB g m = .ok c) : readR g m .finite = .ok c.refined ∧
    ∃ b, behaviors g m = .ok b ∧ c.model = b.model ∧ c.asks = b.answers.map (·.brief) ∧
      c.judged = b.answers.filterMap (·.judged) ∧ c.owes = b.dues.map (·.brief) ∧ c.all = b.dues.filterMap (·.runs) ∧
      c.goals = b.dues.filterMap (·.goal) := by
  unfold readB at h
  split at h <;> try contradiction
  rename_i r read
  split at h <;> try contradiction
  rename_i b all
  cases h
  exact ⟨read, b, all, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem boundR_of_boundB {g m scope c} (h : BoundB g m scope c) : BoundR g m .finite scope c.refined :=
  ⟨(readB_parts h.1).1, h.2⟩

/-- **Projection.** Nothing that is judged here makes a model safe that was not. -/
theorem safeR_of_safeB {g m scope ps ks} : SafeB g m scope ps ks → SafeR g m .finite scope
  | ⟨c, b, safe, _⟩ => ⟨c.refined, boundR_of_boundB b, safe⟩

theorem safeB_of_safeR {g m scope c ps ks} (bound : BoundB g m scope c) (safe : SafeR g m .finite scope)
    (props : ∀ k ∈ ps, ∃ j ∈ c.judged, j.at_ = k ∧ c.temporal.Holds j)
    (goals : ∀ k ∈ ks, ∃ f ∈ c.goals, f.refined.at_ = k ∧ c.fair.Holds f.fair) : SafeB g m scope ps ks := by
  obtain ⟨r, b, s⟩ := safe
  cases Except.ok.inj (b.1.symm.trans (readB_parts bound.1).1)
  exact ⟨c, bound, s, props, goals⟩

theorem safeB_nil {g m scope c} (bound : BoundB g m scope c) : SafeB g m scope [] [] ↔ SafeR g m .finite scope :=
  ⟨safeR_of_safeB, fun s => safeB_of_safeR bound s (by simp) (by simp)⟩

/-! ## Each property and each request is the one that the source writes -/

/-- `f` runs what `q` names, and has the fairness of its spec, on the states of that spec. -/
structure Goal.Runs (f : Goal) (env : Env) (owner : String) (q : Request) : Prop where
  place : f.refined.at_ = q.at_
  points : entryPoints env owner q = .ok (f.refined.map, f.refined.init, f.refined.next, f.refined.image)
  table : ∃ defs linked, defsOf env = .ok defs ∧
    link env (rootsOf f.refined.map f.refined.init f.refined.next) = .ok linked ∧
    f.refined.table = { linked with defs }
  goals : Reading.Reads ⟨f.goals, f.views⟩ env f.refined.image (fairSetting q.pending.target)

theorem goalOf_runs {env defs owner q f} (types : defsOf env = .ok defs) (h : goalOf env defs owner q = .ok f) :
    f.Runs env owner q := by
  unfold goalOf at h
  split at h <;> try contradiction
  rename_i points
  split at h <;> try contradiction
  rename_i p linked
  split at h <;> try contradiction
  rename_i x goals
  cases h
  exact ⟨rfl, points, ⟨defs, p, types, linked, rfl⟩, readingOf_reads types goals⟩

/-- `x` is the fairness that the model sets, read in the scene of the source. -/
def Sets (plan : Plan) (m : String) (x : Reading) (env : Env) (owner : String) (state : Nat) : Prop :=
  F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧
    ∃ fair, leftOut plan "fairness" = .ok fair ∧ x.Reads env state fair

/-- Ordinary properties keep their source connection. For an expanded formula the source fixes both the table
and the whole formula, including every instance. -/
structure JudgedT.ReadsB (j : JudgedT) (plan : Plan) (m : String) (env : Env) (state : Nat) (q : Query) : Prop where
  place : j.at_ = q.at_
  form : j.Reads env state q ∨ ∃ defs, defsOf env = .ok defs ∧
    expandedProperty plan m env defs state true q = some (j.table, j.form)

/-- A property is judged exactly if it is selected, and then as it is written, under the fairness that the model
sets. -/
def Answer.FitsB (a : Answer) (plan : Plan) (m : String) (x : Reading) : Prop :=
  match a.judged with
  | none => a.asked.judged = false
  | some j => a.asked = .selected j.form.parts ∧ ∃ env owner state, Sets plan m x env owner state ∧
      j.ReadsB plan m env state a.query

/-- And so is a fair request, with an instance of every clause of the spec. -/
def Due.Fits (r : Due) (plan : Plan) (m : String) (x : Reading) : Prop :=
  match r.goal with
  | none => r.owed.judged = false
  | some f => r.plain = none ∧ r.owed = .selected f.goals.instances ∧ f.goals.vacant = [] ∧
      ∃ env owner state, Sets plan m x env owner state ∧ f.Runs env owner r.request

theorem dueWith_request {fair : Request → Due} (same : ∀ q, (fair q).request = q) (x : Obligation × Option Refined) :
    (dueWith fair x).request = x.1.request := by
  unfold dueWith
  split
  · exact same _
  · rfl

theorem dueWith_fits {fair : Request → Due} {plan m x} (fits : ∀ q, (fair q).Fits plan m x)
    (y : Obligation × Option Refined) : (dueWith fair y).Fits plan m x := by
  unfold dueWith
  split
  · exact fits _
  · rfl

/-- What a reading of the source gives, whichever branch gave it: every property and every request once and in its
order, each as it fits, and nothing judged in a model with constraints. -/
theorem behaviors_fits {g m plan fs b} (p : prepare g m = .ok (plan, fs)) (h : behaviors g m = .ok b) :
    queries plan = .ok (b.answers.map (·.query)) ∧ requests g m = .ok (b.dues.map (·.request)) ∧
      (∀ a ∈ b.answers, a.FitsB plan m b.model) ∧ (∀ r ∈ b.dues, r.Fits plan m b.model) ∧
      ((∃ a ∈ b.answers, a.judged.isSome) ∨ (∃ r ∈ b.dues, r.goal.isSome) → fs = []) := by
  unfold behaviors at h
  split at h <;> try contradiction
  rename_i xs all
  have read := (placed_fits p all).1
  rw [p] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i qs fair symmetry asks fairly _
  have shape : ∀ {fair : Request → Due}, (∀ q, (fair q).request = q) →
      requests g m = .ok ((xs.map (dueWith fair)).map (·.request)) := by
    intro fair same
    rw [read, List.map_map]
    exact congrArg _ (List.map_congr_left fun y _ => (dueWith_request same y).symm)
  have closed : ∀ {a : AskedT} {w : Owed}, a.judged = false → w.judged = false →
      Behaviors.mk .none (qs.map (⟨·, a, .none⟩)) (xs.map (dueWith (closedDue w))) = b →
      queries plan = .ok (b.answers.map (·.query)) ∧ requests g m = .ok (b.dues.map (·.request)) ∧
        (∀ a ∈ b.answers, a.FitsB plan m b.model) ∧ (∀ r ∈ b.dues, r.Fits plan m b.model) ∧
        ((∃ a ∈ b.answers, a.judged.isSome) ∨ (∃ r ∈ b.dues, r.goal.isSome) → fs = []) := by
    rintro a w no no' rfl
    refine ⟨by simpa [Function.comp_def] using asks, shape fun _ => rfl, fun a ha => ?_, fun r hr => ?_, ?_⟩
    · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
      exact no
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
      exact dueWith_fits (fair := closedDue w) (fun _ => no') y
    · rintro (⟨a, ha, yes⟩ | ⟨r, hr, yes⟩)
      · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
        cases yes
      · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
        unfold dueWith at yes
        split at yes <;> cases yes
  split at h
  · exact closed rfl rfl (Except.ok.inj h)
  split at h
  · exact closed rfl rfl (Except.ok.inj h)
  rename_i free
  split at h
  · exact closed rfl rfl (Except.ok.inj h)
  split at h <;> try contradiction
  rename_i env defs owner s
  obtain ⟨reads, types⟩ := scene_reads s
  split at h <;> try contradiction
  rename_i state place
  split at h
  · exact closed rfl rfl (Except.ok.inj h)
  rename_i x model
  cases h
  have sets : Sets plan m x env owner state := ⟨reads, place, fair, fairly, readingOf_reads types model⟩
  refine ⟨by simpa [Function.comp_def, answerB_query] using asks, shape fun q => ?_, fun a ha => ?_, fun r hr => ?_,
    fun _ => by simpa using free⟩
  · unfold judgedDue
    split
    · rfl
    · split <;> rfl
  · obtain ⟨q, _, rfl⟩ := List.mem_map.mp ha
    unfold answerB
    split
    · rename_i j e
      have old := judgedOfT_reads types e
      exact ⟨rfl, env, owner, state, sets, old.place, Or.inl old⟩
    · split
      · rename_i t f bound
        refine ⟨rfl, env, owner, state, sets, rfl, Or.inr ⟨defs, types, ?_⟩⟩
        unfold expandedProperty at bound ⊢
        cases h : expandedFormula plan m env defs state q <;> rw [h] at bound
        · split at bound <;> first | exact bound | contradiction
        · exact bound
      · rfl
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
    refine dueWith_fits (fun q => ?_) y
    unfold judgedDue
    split
    · rename_i w _
      exact (rfl : (Owed.unsupported w).judged = false)
    · rename_i f e
      split
      · rename_i none
        exact ⟨rfl, rfl, List.isEmpty_iff.mp none, env, owner, state, sets, goalOf_runs types e⟩
      · exact (rfl : (Owed.vacant f.goals.vacant).judged = false)

theorem behaviors_prepared {g m b} (h : behaviors g m = .ok b) : ∃ p, prepare g m = .ok p := by
  unfold behaviors at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  exact ⟨_, by assumption⟩

/-- The properties that are judged. -/
def BehaviorContext.selected (c : BehaviorContext) : List Occurrence := (c.asks.filter (·.2.judged)).map (·.1)

/-- The fair requests that are judged. -/
def BehaviorContext.chosen (c : BehaviorContext) : List Occurrence := (c.owes.filter (·.2.judged)).map (·.1)

theorem answersB_selected {plan m x} : ∀ {as : List Answer}, (∀ a ∈ as, a.FitsB plan m x) →
    (as.filterMap (·.judged)).map (·.at_) = ((as.map (·.brief)).filter (·.2.judged)).map (·.1)
  | [], _ => rfl
  | ⟨q, a, .none⟩ :: as, h => by
    have one : a.judged = false := h _ List.mem_cons_self
    have more := answersB_selected fun a ha => h a (List.mem_cons_of_mem _ ha)
    simp [Answer.brief, one, more]
  | ⟨q, a, some j⟩ :: as, h => by
    obtain ⟨yes, _, _, _, _, runs⟩ := h _ List.mem_cons_self
    have more := answersB_selected fun a ha => h a (List.mem_cons_of_mem _ ha)
    dsimp only at yes runs
    simp [Answer.brief, yes, AskedT.judged, more, runs.place]

theorem dues_selected {plan m x} : ∀ {rs : List Due}, (∀ r ∈ rs, r.Fits plan m x) →
    (rs.filterMap (·.goal)).map (·.refined.at_) = ((rs.map (·.brief)).filter (·.2.judged)).map (·.1)
  | [], _ => rfl
  | ⟨q, w, p, none⟩ :: rs, h => by
    have one : w.judged = false := h _ List.mem_cons_self
    have more := dues_selected fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp [Due.brief, one, more]
  | ⟨q, w, p, some f⟩ :: rs, h => by
    obtain ⟨_, yes, _, _, _, _, _, runs⟩ := h _ List.mem_cons_self
    have more := dues_selected fun r hr => h r (List.mem_cons_of_mem _ hr)
    dsimp only at yes runs
    simp [Due.brief, yes, Owed.judged, more, runs.place]

/-- **One fairness for everything that is judged.** Every property and every request of the source has one standing,
in its order, and the judged ones are the selected ones. Each judged property is the formula that the source writes,
each judged request runs what its spec says, and for all of them `c.model` is the fairness that the model sets. Such a
model has no constraints. -/
theorem attachedB {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (h : readB g m = .ok c) :
    ∃ qs rs, queries plan = .ok qs ∧ requests g m = .ok rs ∧ c.asks.map (·.1) = qs.map (·.at_) ∧
      c.owes.map (·.1) = rs.map (·.at_) ∧ c.judged.map (·.at_) = c.selected ∧
      c.goals.map (·.refined.at_) = c.chosen ∧ (c.judged ≠ [] ∨ c.goals ≠ [] → fs = []) ∧
      (∀ j ∈ c.judged, ∃ q ∈ qs, (q.at_, .selected j.form.parts) ∈ c.asks ∧
        ∃ env owner state, Sets plan m c.model env owner state ∧ j.ReadsB plan m env state q) ∧
      ∀ f ∈ c.goals, ∃ q ∈ rs, (q.at_, .selected f.goals.instances) ∈ c.owes ∧ f.goals.vacant = [] ∧
        ∃ env owner state, Sets plan m c.model env owner state ∧ f.Runs env owner q := by
  obtain ⟨_, b, all, model, asks, judged, owes, _, goals⟩ := readB_parts h
  obtain ⟨read, read', fits, fits', free⟩ := behaviors_fits p all
  refine ⟨_, _, read, read', by simp [asks, Answer.brief, Function.comp_def],
    by simp [owes, Due.brief, Function.comp_def], ?_, ?_, fun some_ => free ?_, fun j hj => ?_, fun f hf => ?_⟩
  · rw [judged, answersB_selected fits, BehaviorContext.selected, asks]
  · rw [goals, dues_selected fits', BehaviorContext.chosen, owes]
  · refine some_.imp (fun some_ => ?_) fun some_ => ?_
    · obtain ⟨j, hj⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨a, ha, e⟩ := List.mem_filterMap.mp (judged ▸ hj)
      exact ⟨a, ha, by rw [e]; rfl⟩
    · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ some_
      obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp (goals ▸ hf)
      exact ⟨r, hr, by rw [e]; rfl⟩
  · obtain ⟨⟨q, a, _⟩, ha, rfl⟩ := List.mem_filterMap.mp (judged ▸ hj)
    obtain ⟨yes, rest⟩ := fits _ ha
    dsimp only at yes rest
    exact ⟨q, List.mem_map.mpr ⟨_, ha, rfl⟩, asks ▸ List.mem_map.mpr ⟨_, ha, by simp [Answer.brief, yes]⟩,
      model ▸ rest⟩
  · obtain ⟨⟨q, w, r, _⟩, hr, rfl⟩ := List.mem_filterMap.mp (goals ▸ hf)
    obtain ⟨_, yes, full, rest⟩ := fits' _ hr
    dsimp only at yes rest
    exact ⟨q, List.mem_map.mpr ⟨_, hr, rfl⟩, owes ▸ List.mem_map.mpr ⟨_, hr, by simp [Due.brief, yes]⟩, full,
      model ▸ rest⟩

theorem readB_prepared {g m c} (h : readB g m = .ok c) : ∃ p, prepare g m = .ok p :=
  let ⟨_, _, all, _⟩ := readB_parts h
  behaviors_prepared all

/-- A place names one judged property, and one judged request. -/
theorem uniqueB {g m c} (h : readB g m = .ok c) :
    (∀ i ∈ c.judged, ∀ j ∈ c.judged, i.at_ = j.at_ → i = j) ∧
      ∀ e ∈ c.goals, ∀ f ∈ c.goals, e.refined.at_ = f.refined.at_ → e = f := by
  obtain ⟨⟨plan, fs⟩, p⟩ := readB_prepared h
  obtain ⟨qs, rs, read, read', places, places', picked, picked', _⟩ := attachedB p h
  have one : (c.judged.map (·.at_)).Nodup := by
    rw [picked]
    exact (places ▸ queries_distinct read : (c.asks.map (·.1)).Nodup).sublist (List.filter_sublist.map _)
  have two : (c.goals.map (·.refined.at_)).Nodup := by
    rw [picked']
    exact (places' ▸ requests_distinct p read' : (c.owes.map (·.1)).Nodup).sublist (List.filter_sublist.map _)
  exact ⟨fun i hi j hj same => unique_of_nodup one hi hj same, fun e he f hf same => unique_of_nodup two he hf same⟩

/-! ## Never both -/

/-- No property holds and has a fair behavior that breaks it. -/
theorem exclusiveB {g m scope scope' ps ks k l} (safe : SafeB g m scope ps ks) (mem : k ∈ ps) :
    ¬ ViolationB g m scope' k l := by
  rintro ⟨d, hd, _, i, hi, place, bad⟩
  obtain ⟨c, hc, _, holds, _⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨j, hj, place', h⟩ := holds k mem
  cases (uniqueB hc.1).1 i hi j hj (place.trans place'.symm)
  exact TemporalContext.exclusive h bad

/-- Nor does a request hold and a fair behavior break a clause of its spec. -/
theorem exclusiveB_goal {g m scope scope' ps ks k i l} (safe : SafeB g m scope ps ks) (mem : k ∈ ks) :
    ¬ BrokenB g m scope' k i l := by
  rintro ⟨d, hd, _, e, he, place, _, x, clause, bad⟩
  obtain ⟨c, hc, _, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨f, hf, place', h⟩ := holds k mem
  cases (uniqueB hc.1).2 e he f hf (place.trans place'.symm)
  obtain ⟨τ, follows, _, no⟩ := bad.fails
  exact no (h.keeps _ bad.behaves bad.fair τ follows x (List.mem_of_getElem? clause))

/-- What a judged request runs is that of a plain one or of a fair one. -/
theorem allB_from {g m c r} (h : readB g m = .ok c) (hr : r ∈ c.all) :
    r ∈ c.refined.refined ∨ ∃ f ∈ c.goals, f.refined = r := by
  obtain ⟨base, b, all, _, _, _, _, runs, goals⟩ := readB_parts h
  obtain ⟨_, xs, placed, _, refined⟩ := readR_parts base
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp (runs ▸ hr)
  unfold Due.runs at e
  cases plain : y.plain with
  | none =>
    rw [plain, Option.none_or, Option.map_eq_some_iff] at e
    obtain ⟨f, fair, rfl⟩ := e
    exact .inr ⟨f, goals ▸ List.mem_filterMap.mpr ⟨y, hy, fair⟩, rfl⟩
  | some r' =>
    rw [plain, Option.some_or] at e
    cases e
    left
    have from_ : ∀ {fair : Request → Due}, (∀ q, (fair q).plain = none) → y ∈ xs.map (dueWith fair) →
        r ∈ c.refined.refined := by
      intro fair no hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      unfold dueWith at plain
      split at plain
      · rw [no] at plain
        cases plain
      · exact refined ▸ List.mem_filterMap.mpr ⟨x, hx, plain⟩
    have judges : ∀ {env defs owner q}, (judgedDue env defs owner q).plain = none := by
      intro env defs owner q
      unfold judgedDue
      split
      · rfl
      · split <;> rfl
    unfold behaviors at all
    rw [placed] at all
    dsimp only at all
    repeat' first
      | contradiction
      | (cases all; first | exact from_ (fun _ => rfl) hy | exact from_ (fun _ => judges) hy)
      | split at all

/-- A safe model has no start or step that fails, but for a fair request that is not among those that hold. -/
theorem exclusiveB_steps {g m scope scope' ps ks tr f} (safe : SafeB g m scope ps ks)
    (bad : UnsafeB g m scope' tr f) : f.at_ ∉ ks ∧ ∃ d, readB g m = .ok d ∧ f.at_ ∈ d.chosen := by
  obtain ⟨d, hd, bad⟩ := bad
  obtain ⟨c, hc, older, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  have failing : ∃ r ∈ d.all, r.at_ = f.at_ ∧ ¬ r.Holds d.refined.steps := by
    unfold RefineContext.Violation at bad
    split at bad
    · rename_i v k
      obtain ⟨before, r, after, e, place, no, _⟩ := firstOpen_some bad.fails
      refine ⟨r, by rw [show d.all = _ from e]; simp, place, fun h => ?_⟩
      rw [h.starts v bad.raw] at no
      cases no
    · rename_i w v before k
      obtain ⟨_, r, _, e, place, no, _⟩ := firstOpen_some bad.fails
      refine ⟨r, by rw [show d.all = _ from e]; simp, place, fun h => ?_⟩
      rw [h.steps ⟨v, w⟩ bad.takes] at no
      cases no
    · exact bad.elim
  obtain ⟨r, hr, place, fails⟩ := failing
  rcases allB_from hc.1 hr with plain | ⟨j, hj, rfl⟩
  · exact absurd (older.2 r plain) fails
  · refine ⟨fun mem => ?_, d, hc.1, ?_⟩
    · obtain ⟨i, hi, at_, h⟩ := holds _ mem
      cases (uniqueB hc.1).2 i hi j hj (at_.trans place.symm)
      exact fails h.safety
    · obtain ⟨⟨plan, fs⟩, p⟩ := readB_prepared hc.1
      obtain ⟨_, _, _, _, _, _, _, picked, _⟩ := attachedB p hc.1
      exact picked ▸ List.mem_map.mpr ⟨j, hj, place⟩

/-! ## No verdict -/

/-- **A view that faults is no verdict.** If a clause of the model watches a view, and at some reachable state an
action or a view of its fairness has no meaning, then no property and no fair request holds, and none fails. -/
theorem unseenB {g m c v} (h : readB g m = .ok c) (views : c.model.views ≠ []) (r : Reached c.program v)
    (no : ¬ c.model.expansion.fairness.Answers v) :
    (∀ scope ps ks, SafeB g m scope ps ks → ps = [] ∧ ks = []) ∧ (∀ scope k l, ¬ ViolationB g m scope k l) ∧
      ∀ scope k i l, ¬ BrokenB g m scope k i l := by
  refine ⟨?_, ?_, ?_⟩
  · rintro scope ps ks ⟨d, hd, _, props, goals⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    refine ⟨List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_, List.eq_nil_iff_forall_not_mem.mpr fun k hk => ?_⟩
    · obtain ⟨_, _, _, holds⟩ := props k hk
      exact no (holds.answers v r).actions
    · obtain ⟨_, _, _, holds⟩ := goals k hk
      exact no (holds.actions v r)
  · rintro scope k l ⟨d, hd, sees, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact no (sees views v r)
  · rintro scope k i l ⟨d, hd, sees, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact no (sees views v r)

/-- The same for a view of the spec of one request, at the image of a reachable state. -/
theorem unseenB_goal {g m c f v} (h : readB g m = .ok c) (hf : f ∈ c.goals) (views : f.views ≠ [])
    (r : Reached c.program v) (no : ∀ a, f.refined.imageOf v = .ok a → ¬ f.goals.fairness.Answers a) :
    (∀ scope ps ks, f.refined.at_ ∈ ks → ¬ SafeB g m scope ps ks) ∧
      ∀ scope i l, ¬ BrokenB g m scope f.refined.at_ i l := by
  constructor
  · rintro scope ps ks mem ⟨d, hd, _, _, goals⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨e, he, place, holds⟩ := goals _ mem
    cases (uniqueB h).2 e he f hf place
    obtain ⟨a, image, answers⟩ := holds.goals v r
    exact no a image answers
  · rintro scope i l ⟨d, hd, _, e, he, place, sees, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    cases (uniqueB h).2 e he f hf place
    obtain ⟨a, image, answers⟩ := sees views v r
    exact no a image answers

/-- What is not judged neither holds nor fails. -/
theorem unjudgedB {g m c k} (h : readB g m = .ok c) :
    (k ∉ c.selected → (∀ scope ps ks, k ∈ ps → ¬ SafeB g m scope ps ks) ∧ ∀ scope l, ¬ ViolationB g m scope k l) ∧
      (k ∉ c.chosen → (∀ scope ps ks, k ∈ ks → ¬ SafeB g m scope ps ks) ∧
        ∀ scope i l, ¬ BrokenB g m scope k i l) := by
  obtain ⟨⟨plan, fs⟩, p⟩ := readB_prepared h
  obtain ⟨_, _, _, _, _, _, picked, picked', _⟩ := attachedB p h
  constructor
  · intro no
    have none : ∀ j ∈ c.judged, j.at_ ≠ k := fun j hj e => no (picked ▸ List.mem_map.mpr ⟨j, hj, e⟩)
    constructor
    · rintro scope ps ks mem ⟨d, hd, _, holds, _⟩
      cases Except.ok.inj (h.symm.trans hd.1)
      obtain ⟨j, hj, e, _⟩ := holds k mem
      exact none j hj e
    · rintro scope l ⟨d, hd, _, j, hj, e, _⟩
      cases Except.ok.inj (h.symm.trans hd.1)
      exact none j hj e
  · intro no
    have none : ∀ f ∈ c.goals, f.refined.at_ ≠ k := fun f hf e => no (picked' ▸ List.mem_map.mpr ⟨f, hf, e⟩)
    constructor
    · rintro scope ps ks mem ⟨d, hd, _, _, holds⟩
      cases Except.ok.inj (h.symm.trans hd.1)
      obtain ⟨f, hf, e, _⟩ := holds k mem
      exact none f hf e
    · rintro scope i l ⟨d, hd, _, f, hf, e, _⟩
      cases Except.ok.inj (h.symm.trans hd.1)
      exact none f hf e

/-- What holds is not empty: every reachable state is on a fair behavior of the model. -/
theorem SafeB.through {g m scope ps ks} (h : SafeB g m scope ps ks) (some_ : ps ≠ [] ∨ ks ≠ []) :
    ∃ c, BoundB g m scope c ∧ c.program.starts ≠ [] ∧ ∀ v, Reached c.program v → c.temporal.Continues v := by
  obtain ⟨c, b, _, props, goals⟩ := h
  refine ⟨c, b, readC_starts (readS_context (readR_steps (readB_parts b.1).1)), ?_⟩
  rcases some_ with some_ | some_
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨_, _, _, holds⟩ := props k hk
    exact holds.closed
  · obtain ⟨k, hk⟩ := List.exists_mem_of_ne_nil _ some_
    obtain ⟨_, _, _, holds⟩ := goals k hk
    exact holds.closed

end F0.V11
