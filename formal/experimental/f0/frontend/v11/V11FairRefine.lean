import V11Temporal

/-!
# Fair refinements, and fairness with finite binders

A request `spec via map` whose spec states a fairness asks two things. The first is what `V11Refine` has: every start
and every step, seen through the map, is one of the spec. The second is judged here: every fair behavior of the
model, seen through the map, is fair for the spec. `readR` leaves such a request open, and that does not change.

As in the Rust lowering and engine (`lower/refine.rs`, `fair_via` in `properties.rs`):

- the fairness of the spec is a goal. It is never assumed, of the spec or of the model;
- an action of the spec is enabled at a state where it gives, from the image of the state, a state of the spec
  other than that image. It is taken by a step whose images are different and are one step of that action,
  whatever action of the model made the step. A step that leaves the image as it is takes none;
- a binder of a fairness (`all p: Proc { weakly_fair(..) }`) stands for one clause for each value. The domains are
  read in the order of the binders, each under the values before it. An action in place is lifted out, and
  takes the values and then the state;
- as for a property, a fair behavior must go on from every reachable state (RFD 0006).

What this file has no meaning for stays open, and says so: a model with constraints or a symmetry, a view
(`changes:`), and a domain that faults or has no value. A clause of the spec without any instance asks for nothing. A
request with one stays open as `vacant`, so that nothing is counted as covered which no instance shows.

This file is a part of the statement. What checks a certificate is in `V11FairRefineCert`, and nothing here may
import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## Clauses with binders -/

/-- A clause of a fairness as the source writes it, with the binders around it, outermost first. A domain reads the
values of the binders before it, and the action reads the state and then all of them, the last bound first. -/
structure Family where
  strong : Bool
  names : List String
  domains : List Core
  body : Act

/-- As in the engine, a binder of a fairness is a name, and takes nothing apart. -/
def binderName : Binder → M String
  | .mk (.mk (.path ⟨[x], _⟩) _) _ _ => pure x.text
  | .mk _ _ s => no "a fairness's binder is a name" s

def domainsOf (env : Env) (ls : Locals) (bs : List Binder) : M (List String × List Core × Locals) := do
  let names ← bs.mapM binderName
  let (steps, ls) ← (elaborator elabFuel env).binders env false ls bs
  pure (names, steps.map (·.1), ls)

/-- An action of one state written in place. The names of the binders around it are its other locals. -/
def closureAct (env : Env) (state : Nat) (ls : Locals) (x : Ident) (t ret : Option TypeExpr) (body : Expr)
    (s : Span) : M Act := do
  let same := fun (t : Option TypeExpr) => match t with
    | some t => do pure (sameTy depth (← typeOf env depth t) (.data state))
    | none => pure true
  unless (← same t) && (← same ret) do no "an action of one state" s
  (elaborator elabFuel env).act ((x.text, .data state) :: ls) (.data state) body

/-- The action of a clause: a path, as before, or one written in place. -/
def bodyOf (env : Env) (state : Nat) (owner : String) (ls : Locals) : Expr → M Act
  | .mk (.closure [.mk x t _] body) s => closureAct { env with owner } state ls x (some t) none body s
  | .mk (.lambda .fn [.mk (.mk (.path ⟨[x], _⟩) _) t _] ret body) s =>
    closureAct { env with owner } state ls x t ret body s
  | e => do pure (.call (← actionAt env state e) [.var 0])

/-- A named fairness does not see the names of the binders around it. No name in source is empty. -/
def hidden (ls : Locals) : Locals := ls.map fun l => ("", l.2)

/-- The clauses of a fairness as the source writes it, in its order, each with the binders around it: `names` and
`ds`, whose values are the locals `ls`. `d` counts the named ones around this one. -/
def families (env : Env) (state : Nat) : Nat → Nat → String → Locals → List String → List Core → Expr →
    M (List Family)
  | 0, _, _, _, _, _, _ => .error .fuel
  | n + 1, d, owner, ls, names, ds, .mk k s =>
    if Nat.blt namedDepth d then no "a fairness that refers to itself" s else
    match k with
    | .seq es => do pure (← es.mapM (families env state n d owner ls names ds)).flatten
    | .quant .all bs (.mk [] e _) => do
      let (more, doms, ls) ← domainsOf { env with owner } ls bs
      families env state n d owner ls (names ++ more) (ds ++ doms) e
    | .path p => match formulaAt env "Fairness" p with
      | some (o, e) => families env state n (d + 1) o (hidden ls) names ds e
      | none => no "a function to Fairness" s
    | .call (.mk (.path p) _) args => match p.segments, args with
      | [f], [.mk none a] =>
        if f.text == "weakly_fair" then do pure [⟨false, names, ds, ← bodyOf env state owner ls a⟩] else
        if f.text == "strongly_fair" then do pure [⟨true, names, ds, ← bodyOf env state owner ls a⟩] else
        no "fairness" s
      | _, [] => match formulaAt env "Fairness" p with
        | some (o, e) => families env state n (d + 1) o (hidden ls) names ds e
        | none => no "a function to Fairness" s
      | _, _ => no "fairness" s
    | _ => no "fairness" s

/-! ## The values of the binders -/

/-- All the lists, in order. A fault or a gap in any of them is one of the whole. -/
def eachR (f : V → Res (List (List V))) : List V → Res (List (List V))
  | [] => .ok []
  | v :: vs => match f v with
    | .fault => .fault
    | .gap g => .gap g
    | .ok xs => match eachR f vs with
      | .fault => .fault
      | .gap g => .gap g
      | .ok ys => .ok (xs ++ ys)

/-- Every choice of values for the domains, in the order of the binders, on top of the values `us`. The last bound
is first. Nothing is cut off: a domain that faults or has no value here gives none at all. -/
def expand (t : Prog) : List Core → List V → Res (List (List V))
  | [], us => .ok [us]
  | d :: ds, us => match elements (eval t budget us d) with
    | .fault => .fault
    | .gap g => .gap g
    | .ok vs => eachR (fun v => expand t ds (v :: us)) vs

/-- `out` takes for each domain one of its values, each domain read under the values before it. -/
inductive Valued (t : Prog) : List Core → List V → List V → Prop where
  | done {us} : Valued t [] us us
  | bind {d ds us vs v out} : elements (eval t budget us d) = .ok vs → v ∈ vs → Valued t ds (v :: us) out →
      Valued t (d :: ds) us out

theorem eachR_mem {f : V → Res (List (List V))} : ∀ {vs outs}, eachR f vs = .ok outs →
    ∀ out, out ∈ outs ↔ ∃ v ∈ vs, ∃ xs, f v = .ok xs ∧ out ∈ xs
  | [], _, h, out => by cases h; simp
  | v :: vs, outs, h, out => by
    unfold eachR at h
    split at h <;> try contradiction
    rename_i xs one
    split at h <;> try contradiction
    rename_i ys more
    cases h
    simp [List.mem_append, eachR_mem more out, one]

theorem eachR_all {f : V → Res (List (List V))} : ∀ {vs outs}, eachR f vs = .ok outs → ∀ v ∈ vs, ∃ xs, f v = .ok xs
  | v :: vs, _, h, w, hw => by
    unfold eachR at h
    split at h <;> try contradiction
    rename_i xs one
    split at h <;> try contradiction
    rename_i ys more
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ⟨xs, one⟩
    · exact eachR_all more w hw

/-- **The expansion has every choice of values, and no other.** -/
theorem expand_mem {t : Prog} : ∀ {ds us outs}, expand t ds us = .ok outs → ∀ out, out ∈ outs ↔ Valued t ds us out
  | [], us, _, h, out => by
    cases h
    rw [List.mem_singleton]
    exact ⟨fun e => e ▸ .done, fun | .done => rfl⟩
  | d :: ds, us, outs, h, out => by
    unfold expand at h
    split at h <;> try contradiction
    rename_i vs dom
    rw [eachR_mem h]
    constructor
    · rintro ⟨v, hv, xs, e, m⟩
      exact .bind dom hv ((expand_mem e out).mp m)
    · intro k
      cases k with
      | bind dom' hv more =>
        cases dom.symm.trans dom'
        obtain ⟨xs, e⟩ := eachR_all h _ hv
        exact ⟨_, hv, xs, e, (expand_mem e out).mpr more⟩

theorem Valued.suffix {t : Prog} {ds us out} (h : Valued t ds us out) : us <:+ out := by
  induction h with
  | done => exact List.suffix_refl _
  | bind _ _ _ ih => exact (List.suffix_cons _ _).trans ih

/-- **And each of them once**, as long as no domain has a value twice. A set never has. -/
theorem expand_once {t : Prog} : ∀ {ds us outs}, expand t ds us = .ok outs →
    (∀ d ∈ ds, ∀ us vs, elements (eval t budget us d) = .ok vs → vs.Nodup) → outs.Nodup
  | [], _, _, h, _ => by cases h; simp
  | d :: ds, us, outs, h, sets => by
    unfold expand at h
    split at h <;> try contradiction
    rename_i vs dom
    have once := sets d List.mem_cons_self _ _ dom
    have sets := fun e he => sets e (List.mem_cons_of_mem _ he)
    clear dom
    induction vs generalizing outs with
    | nil => cases h; simp
    | cons v vs ih =>
      unfold eachR at h
      split at h <;> try contradiction
      rename_i xs one
      split at h <;> try contradiction
      rename_i ys more
      cases h
      obtain ⟨new, once⟩ := List.nodup_cons.mp once
      refine List.nodup_append.mpr ⟨expand_once one sets, ih _ more once, fun a ha b hb e => ?_⟩
      subst e
      obtain ⟨w, hw, zs, z, m⟩ := (eachR_mem more a).mp hb
      have p := ((expand_mem one a).mp ha).suffix
      have q := ((expand_mem z a).mp m).suffix
      have := (List.suffix_of_suffix_length_le p q (by simp)).eq_of_length (by simp)
      exact new ((List.cons.inj this).1 ▸ hw)

/-! ## One clause for each choice -/

/-- One clause of a fairness with binders: which one the source writes, by the position of the setting and its
place there from 0, and the values of the binders around it, outermost first. -/
structure Instance where
  at_ : Occurrence
  strong : Bool
  names : List String
  values : List V
  deriving DecidableEq

/-- What an instance runs: the action of its clause, with the values and then the state as its arguments. The
actions of the clauses begin at `bodies`. -/
def Instance.entry (bodies : Nat) (i : Instance) : Act :=
  .call (bodies + i.at_.index) (i.values.map .lit ++ [.var 0])

/-- A fairness without binders, as `V11Temporal` reads one, and where each of its clauses is from. -/
structure Expansion where
  table : Prog
  /-- The place of the first instance among the actions. The others follow in order. -/
  first : Nat
  /-- Every clause that the source writes, one without instances too. -/
  written : List Occurrence
  instances : List Instance

def Expansion.none : Expansion := ⟨⟨[], [], []⟩, 0, [], []⟩

def clausesFrom : Nat → List Instance → List Clause
  | _, [] => []
  | n, i :: is => ⟨i.strong, n⟩ :: clausesFrom (n + 1) is

theorem clausesFrom_length : ∀ {n is}, (clausesFrom n is).length = is.length
  | _, [] => rfl
  | _, _ :: _ => congrArg (· + 1) clausesFrom_length

def Expansion.fairness (x : Expansion) : Fairness := ⟨x.table, clausesFrom x.first x.instances⟩

/-- The clauses of the source for which no binder has a value. They say nothing. -/
def Expansion.vacant (x : Expansion) : List Occurrence :=
  x.written.filter fun k => !x.instances.any (·.at_ = k)

/-- What a clause and its domains reach in the declarations. -/
def Family.roots (f : Family) : List Entry := f.domains.flatMap (coreCalls budget) ++ actCalls budget f.body

def instancesFrom (t : Prog) (position : Nat) : Nat → List Family → M (List Instance)
  | _, [] => .ok []
  | i, f :: fs => match expand t f.domains [] with
    | .fault => .error (.frame "a domain of a fairness faults")
    | .gap g => .error g
    | .ok uss => match instancesFrom t position (i + 1) fs with
      | .error w => .error w
      | .ok rest => .ok (uss.map (fun us => ⟨⟨position, i⟩, f.strong, f.names, us.reverse⟩) ++ rest)

/-- The table of the declarations `t`, then the actions of the clauses, then the instances. -/
def expansionOn (t : Prog) (position : Nat) (fs : List Family) (is : List Instance) : Expansion :=
  let acts := t.acts ++ fs.map (·.body)
  { table := { t with acts := acts ++ is.map (·.entry t.acts.length) }, first := acts.length
    written := (List.range fs.length).map (⟨position, ·⟩), instances := is }

/-- The fairness that a setting says, with its position, or none. -/
def expansionOf (env : Env) (defs : Defs) (state : Nat) : Option (Nat × Expr) → M Expansion
  | .none => pure .none
  | some (position, e) => do
    let fs ← families env state elabFuel 0 "" [] [] [] e
    let t ← link env (fs.flatMap Family.roots)
    let is ← instancesFrom { t with defs } position 0 fs
    pure (expansionOn { t with defs } position fs is)

/-- `x` has the clauses that the setting says, for the values that its domains have. -/
def Expansion.Reads (x : Expansion) (env : Env) (state : Nat) : Option (Nat × Expr) → Prop
  | .none => x = .none
  | some (position, e) => ∃ fs defs t, families env state elabFuel 0 "" [] [] [] e = .ok fs ∧
      defsOf env = .ok defs ∧ link env (fs.flatMap Family.roots) = .ok t ∧
      instancesFrom { t with defs } position 0 fs = .ok x.instances ∧
      x = expansionOn { t with defs } position fs x.instances

theorem expansionOf_reads {env defs state set x} (types : defsOf env = .ok defs)
    (h : expansionOf env defs state set = .ok x) : x.Reads env state set := by
  unfold expansionOf at h
  split at h
  · cases h
    exact (rfl : Expansion.none = .none)
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i fs read
    split at h <;> try contradiction
    rename_i t linked
    split at h <;> try contradiction
    rename_i is all
    cases h
    exact ⟨fs, defs, t, read, types, linked, all, rfl⟩

/-! ### The expansion says what the binders say -/

/-- What one clause asks of a run, for an action given by the states other than `v` that it gives from `v`. -/
def KeepsBy (strong : Bool) (changes : V → Res (List V)) (σ : Nat → V) : Prop :=
  (match strong with
    | false => ∀ n, ∃ m, n ≤ m ∧ changes (σ m) = .ok []
    | true => ∃ n, ∀ m, n ≤ m → changes (σ m) = .ok []) ∨
  ∀ n, ∃ m, n ≤ m ∧ ∃ ws, changes (σ m) = .ok ws ∧ σ (m + 1) ∈ ws

theorem Fairness.keeps_by {f : Fairness} {σ k} : f.Keeps σ k ↔ KeepsBy k.strong (f.changes k) σ := Iff.rfl

/-- The states other than `v` that the action of the clause gives from `v`, for the values `us` of its binders. -/
def Family.changes (f : Family) (p : Prog) (us : List V) (v : V) : Res (List V) :=
  match (run p (budget - 2) (v :: us) f.body).whole with
  | .ok ws => .ok (ws.filter (!v.same ·))
  | .fault => .fault
  | .gap g => .gap g

theorem nth_get {α} : ∀ {xs : List α} {i}, nth xs i = xs[i]?
  | [], _ => by simp [nth]
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp [nth, @nth_get α xs i]

theorem frame_eq : ∀ {vs env}, frame vs env = vs.reverse ++ env
  | [], _ => rfl
  | v :: vs, env => by simp [frame, @frame_eq vs (v :: env)]

theorem evals_values {p n env v} : ∀ {us : List V},
    evals (eval p (n + 1) (v :: env)) (us.map .lit ++ [.var 0]) = .ok (us ++ [v])
  | [] => rfl
  | u :: us => by
    simp only [List.map_cons, List.cons_append, evals, @evals_values p n env v us]
    rfl

/-- Calling an instance runs the action of its clause, with the state and the values of the binders as locals. -/
theorem run_instance {p : Prog} {n a b body v} {us : List V}
    (entry : nth p.acts a = some (.call b (us.map .lit ++ [.var 0])))
    (at_ : nth p.acts b = some body) :
    run p (n + 3) [] (.call a [.lit v]) = run p (n + 1) (v :: us.reverse) body := by
  have one : run p (n + 3) [] (.call a [.lit v]) = run p (n + 2) [v] (.call b (us.map .lit ++ [.var 0])) := by
    show rnCall p (interp p (n + 2)) [] a [.lit v] = _
    unfold rnCall
    rw [show evals ((interp p (n + 2)).ev []) [.lit v] = .ok [v] from rfl]
    simp only [Run.after, entry]
    rfl
  rw [one]
  show rnCall p (interp p (n + 1)) [v] b _ = _
  unfold rnCall
  rw [show evals ((interp p (n + 1)).ev [v]) (us.map .lit ++ [.var 0]) = .ok (us ++ [v]) from evals_values]
  simp only [Run.after, at_, frame_eq, List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
    List.singleton_append, List.append_nil]
  rfl

theorem instancesFrom_mem {t position} : ∀ {fs i is}, instancesFrom t position i fs = .ok is → ∀ x, x ∈ is ↔
    ∃ j f us, fs[j]? = some f ∧ Valued t f.domains [] us ∧ x = ⟨⟨position, i + j⟩, f.strong, f.names, us.reverse⟩
  | [], _, _, h, x => by cases h; simp
  | f :: fs, i, is, h, x => by
    unfold instancesFrom at h
    split at h <;> try contradiction
    rename_i uss all
    split at h <;> try contradiction
    rename_i rest more
    cases h
    rw [List.mem_append, List.mem_map, instancesFrom_mem more]
    constructor
    · rintro (⟨us, m, rfl⟩ | ⟨j, g, us, at_, k, rfl⟩)
      · exact ⟨0, f, us, rfl, (expand_mem all us).mp m, rfl⟩
      · exact ⟨j + 1, g, us, at_, k, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩
    · rintro ⟨j, g, us, at_, k, rfl⟩
      cases j with
      | zero =>
        cases at_
        exact .inl ⟨us, (expand_mem all us).mpr k, rfl⟩
      | succ j => exact .inr ⟨j, g, us, at_, k, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩

theorem mem_clausesFrom {k} : ∀ {is n}, k ∈ clausesFrom n is ↔ ∃ j i, is[j]? = some i ∧ k = ⟨i.strong, n + j⟩
  | [], _ => by simp [clausesFrom]
  | i :: is, n => by
    rw [clausesFrom, List.mem_cons, mem_clausesFrom]
    constructor
    · rintro (rfl | ⟨j, x, at_, rfl⟩)
      · exact ⟨0, i, rfl, rfl⟩
      · exact ⟨j + 1, x, at_, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩
    · rintro ⟨j, x, at_, rfl⟩
      cases j with
      | zero => cases at_; exact .inl rfl
      | succ j => exact .inr ⟨j, x, at_, by rw [Nat.add_assoc, Nat.add_comm 1 j]⟩

/-- An instance of the expansion runs the action of its clause under its values. -/
theorem expansionOn_changes {t position fs is j v} {f : Family} {i : Instance}
    (at_ : is[j]? = some i) (clause : fs[i.at_.index]? = some f) :
    (expansionOn t position fs is).fairness.changes ⟨i.strong, (expansionOn t position fs is).first + j⟩ v =
      f.changes (expansionOn t position fs is).table i.values.reverse v := by
  have body : nth (expansionOn t position fs is).table.acts (t.acts.length + i.at_.index) = some f.body := by
    obtain ⟨lt, _⟩ := List.getElem?_eq_some_iff.mp clause
    simp only [expansionOn, nth_get]
    rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega)]
    simp [clause]
  have entry : nth (expansionOn t position fs is).table.acts ((expansionOn t position fs is).first + j) =
      some (i.entry t.acts.length) := by
    simp only [expansionOn, nth_get]
    rw [List.getElem?_append_right (by omega)]
    simp [at_]
  unfold Fairness.changes Family.changes
  rw [show budget = budget - 3 + 3 from rfl]
  simp only [Expansion.fairness]
  rw [run_instance entry body]
  rfl

/-- **The expansion is exact.** A run keeps the clauses without binders exactly if it keeps each clause that the
source writes, for every choice of values from the domains of its binders. -/
theorem expansion_exact {x : Expansion} {env state position e σ} (h : x.Reads env state (some (position, e))) :
    ∃ fs t, families env state elabFuel 0 "" [] [] [] e = .ok fs ∧ (x.fairness.Fair σ ↔
      ∀ f ∈ fs, ∀ us, Valued t f.domains [] us → KeepsBy f.strong (f.changes x.table us) σ) := by
  obtain ⟨fs, defs, t, read, _, _, all, same⟩ := h
  refine ⟨fs, { t with defs }, read, ?_⟩
  generalize x.instances = is at all same
  subst same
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

/-! ### The older reader -/

/-- A clause as `V11Temporal` has it, among those with binders. -/
def Clause.family (k : Clause) : Family := ⟨k.strong, [], [], .call k.act [.var 0]⟩

theorem mapM_map {α β γ} {f : α → M β} {g : α → M γ} {h : β → γ} : ∀ {xs : List α} {ys : List β},
    (∀ x ∈ xs, ∀ y, f x = .ok y → g x = .ok (h y)) → xs.mapM f = .ok ys → xs.mapM g = .ok (ys.map h)
  | [], _, _, e => by
    rw [List.mapM_nil] at e ⊢
    cases e
    rfl
  | x :: xs, _, all, e => by
    simp only [List.mapM_cons, Bind.bind, Except.bind, Pure.pure, Except.pure] at e ⊢
    split at e <;> try contradiction
    rename_i y one
    split at e <;> try contradiction
    rename_i ys more
    cases e
    simp only [all x List.mem_cons_self y one, mapM_map (fun z hz => all z (List.mem_cons_of_mem _ hz)) more,
      List.map_cons]

theorem bodyOf_path {env state owner a i} (h : actionAt env state a = .ok i) :
    bodyOf env state owner [] a = .ok (.call i [.var 0]) := by
  unfold bodyOf
  split
  · cases h
  · cases h
  · simp only [h, Bind.bind, Except.bind, Pure.pure, Except.pure]

/-- **What the older reader reads, this one reads as well**, and as the same clauses. -/
theorem families_plain {env state} : ∀ {n d owner e ks}, clauses env state n d e = .ok ks →
    families env state n d owner [] [] [] e = .ok (ks.map Clause.family)
  | 0, _, _, _, _, h => by cases h
  | n + 1, d, owner, .mk k s, ks, h => by
    unfold clauses at h
    unfold families
    split at h
    · cases h
    rename_i few
    rw [ite_eq_right few]
    split at h
    · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h ⊢
      split at h <;> try contradiction
      rename_i kss all
      cases h
      rw [mapM_map (h := List.map Clause.family) (fun x _ y e => families_plain e) all]
      simp only [List.map_flatten]
    · split at h <;> try contradiction
      rename_i o e at_
      simp only [at_]
      exact families_plain h
    · rename_i p s' args
      dsimp only at h ⊢
      split at h
      · rename_i f a segs
        simp only [segs]
        split at h
        · rename_i weak
          simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
          split at h <;> try contradiction
          rename_i i act
          cases h
          simp only [weak, ite_true, bodyOf_path act, Bind.bind, Except.bind, Pure.pure, Except.pure]
          rfl
        · rename_i weak
          split at h
          · rename_i strong
            simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
            split at h <;> try contradiction
            rename_i i act
            cases h
            simp only [weak, strong, ite_true, bodyOf_path act, Bind.bind, Except.bind, Pure.pure, Except.pure]
            rfl
          · cases h
      · split at h <;> try contradiction
        rename_i o e at_
        simp only [at_]
        exact families_plain h
      · cases h
    · cases h

/-! ## Which requests are judged -/

/-- What becomes of a request. Every other answer than `selected`, or `plain` of a selected one, leaves it open. -/
inductive Owed where
  /-- The spec states no fairness, and `V11Refine` says what becomes of the request. -/
  | plain (s : Standing)
  /-- It is judged, and this is every clause of the spec's fairness, for each choice of values. -/
  | selected (goals : List Instance)
  /-- These clauses of the spec have no instance, so nothing would show that they hold. -/
  | vacant (ks : List Occurrence)
  /-- The model has constraints of states or steps. -/
  | constrained
  /-- The model states a symmetry. -/
  | reduced
  /-- There is no meaning here for the fairness of the model, which is what a fair behavior is about. -/
  | unfair (why : Gap)
  /-- There is none for the map, for an action of the spec or for its fairness. -/
  | unsupported (why : Gap)
  deriving DecidableEq

def Owed.judged : Owed → Bool
  | .selected _ => true
  | _ => false

/-- A request whose spec states a fairness: the map and the steps of the spec, as for one without, and the
clauses of the spec. Their actions are about the states of the spec. -/
structure FairRefined where
  refined : Refined
  goals : Expansion

/-- What a spec sets as its fairness, with the place among its entries. -/
def fairSetting (s : SpecItem) : Option (Nat × Expr) :=
  (settingAt s.entries "fairness").map fun x => (x.1, x.2.1)

def fairOf (env : Env) (defs : Defs) (owner : String) (q : Request) : M FairRefined :=
  match entryPoints env owner q with
  | .error w => .error w
  | .ok (map, init, next, image) => match link env (rootsOf map init next) with
    | .error w => .error w
    | .ok p => match expansionOf env defs image (fairSetting q.pending.target) with
      | .error w => .error w
      | .ok x => .ok ⟨⟨q.at_, { p with defs }, map, init, next, image⟩, x⟩

structure Row where
  request : Request
  owed : Owed
  plain : Option Refined
  fair : Option FairRefined

def Row.brief (r : Row) : Occurrence × Owed := (r.request.at_, r.owed)

/-- What a judged request runs, for its safety. -/
def Row.runs (r : Row) : Option Refined := r.plain.or (r.fair.map (·.refined))

/-- One request, given what `V11Refine` makes of it and what to do with one that it finds fair. -/
def rowWith (fair : Request → Row) (x : Obligation × Option Refined) : Row :=
  if x.1.standing = .fair then fair x.1.request else ⟨x.1.request, .plain x.1.standing, x.2, none⟩

def shut (w : Owed) (q : Request) : Row := ⟨q, w, none, none⟩

def judgedRow (env : Env) (defs : Defs) (owner : String) (q : Request) : Row :=
  match fairOf env defs owner q with
  | .error w => shut (.unsupported w) q
  | .ok f => if f.goals.vacant.isEmpty then ⟨q, .selected f.goals.instances, none, some f⟩ else
    shut (.vacant f.goals.vacant) q

/-- Every request of the source with what becomes of it, and the fairness of the model, which is read only if a
request needs it. -/
def rows (g : Graph) (m : String) : Except Refusal (Expansion × List Row) :=
  match placed g m .finite with
  | .error e => .error e
  | .ok xs => if xs.all (fun x => x.1.standing ≠ .fair) then .ok (.none, xs.map (rowWith (shut .constrained))) else
    match prepare g m with
    | .error e => .error (.admission e)
    | .ok (plan, fs) => match leftOut plan "fairness", leftOut plan "symmetry" with
      | .error e, _ | _, .error e => .error (.admission e)
      | .ok fair, .ok symmetry =>
        if !fs.isEmpty then .ok (.none, xs.map (rowWith (shut .constrained))) else
        if symmetry.isSome then .ok (.none, xs.map (rowWith (shut .reduced))) else
        match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match declAt env owner with
          | none => .error (.gap (.name owner))
          | some state => match expansionOf env defs state fair with
            | .error w => .ok (.none, xs.map (rowWith (shut (.unfair w))))
            | .ok x => .ok (x, xs.map (rowWith (judgedRow env defs owner)))

structure FairContext where
  /-- What `readR` gives by the finite route. It alone decides the states, the steps and the requests without
  fairness. -/
  base : RefineContext
  /-- The fairness of the model, without binders. -/
  model : Expansion
  /-- Every request in source order, with what becomes of it. -/
  standings : List (Occurrence × Owed)
  /-- What every judged request runs, a fair one too, in the same order. -/
  all : List Refined
  /-- The judged ones whose spec states a fairness. -/
  judged : List FairRefined

/-- The entry point for a model whose fair requests are judged. -/
def readF (g : Graph) (m : String) : Except Refusal FairContext :=
  match readR g m .finite with
  | .error e => .error e
  | .ok c => match rows g m with
    | .error e => .error e
    | .ok (x, rs) => .ok ⟨c, x, rs.map (·.brief), rs.filterMap (·.runs), rs.filterMap (·.fair)⟩

/-! ## What a fair request owes -/

abbrev FairContext.program (c : FairContext) : Program := c.base.steps.context.base

/-- The model with its fairness, and no property. -/
def FairContext.temporal (c : FairContext) : TemporalContext := ⟨c.base, c.model.fairness, [], []⟩

/-- Every request that is judged, for its starts and its steps. -/
def FairContext.whole (c : FairContext) : RefineContext := { c.base with refined := c.all }

/-- `τ` is `σ` seen through the map. -/
def Refined.Follows (r : Refined) (σ τ : Nat → V) : Prop := ∀ n, r.imageOf (σ n) = .ok (τ n)

/-- Every action of a fairness has a meaning at `v`, without a fault. -/
def Fairness.Answers (f : Fairness) (v : V) : Prop := ∀ k ∈ f.clauses, ∃ ws, f.changes k v = .ok ws

/-- The request holds. Its safety is that of a request without fairness, and by `closed` the rest is about every
reachable state. The fairness of the spec is what `keeps` concludes, and is no hypothesis of anything here. -/
structure FairContext.Holds (c : FairContext) (f : FairRefined) : Prop where
  safety : f.refined.Holds c.base.steps
  actions : ∀ v, Reached c.program v → c.model.fairness.Answers v
  goals : ∀ v, Reached c.program v → ∃ a, f.refined.imageOf v = .ok a ∧ f.goals.fairness.Answers a
  closed : ∀ v, Reached c.program v → c.temporal.Continues v
  keeps : ∀ σ, c.program.Behaves σ → c.model.fairness.Fair σ → ∀ τ, f.refined.Follows σ τ →
    f.goals.fairness.Fair τ

/-- The behavior `σ` is fair, and seen through the map it does not keep the clause `k` of the spec. Nothing else
fails on it: no state, no step property, and no start or step of a judged request, this one too. -/
structure FairContext.Refutes (c : FairContext) (f : FairRefined) (k : Clause) (σ : Nat → V) : Prop where
  behaves : c.program.Behaves σ
  clean : ∀ n, c.program.diagnostic (σ n) = .ok none
  opens : c.whole.opens (σ 0) = .ok none
  quiet : ∀ n, c.base.steps.judge ⟨σ n, σ (n + 1)⟩ = .ok none
  refines : ∀ n, c.whole.moves ⟨σ n, σ (n + 1)⟩ = .ok none
  actions : ∀ n, c.model.fairness.Answers (σ n)
  fair : c.model.fairness.Fair σ
  fails : ∃ τ, f.refined.Follows σ τ ∧ (∀ n, f.goals.fairness.Answers (τ n)) ∧ ¬ f.goals.fairness.Keeps τ k

/-! ## The certified statements -/

def BoundF (g : Graph) (m : String) (scope : Coverage) (c : FairContext) : Prop :=
  readF g m = .ok c ∧ c.program.scope = scope

/-- `SafeR`, and each fair request in `ks` holds. `FairRefineStatementV11` says what a claim covers. -/
def SafeF (g : Graph) (m : String) (scope : Coverage) (ks : List Occurrence) : Prop :=
  ∃ c, BoundF g m scope c ∧ c.base.Safe ∧ ∀ k ∈ ks, ∃ f ∈ c.judged, f.refined.at_ = k ∧ c.Holds f

/-- The behavior of a lasso is fair, and does not keep instance `i` of the fairness that request `k` asks for. -/
def ViolationF (g : Graph) (m : String) (scope : Coverage) (k : Occurrence) (i : Nat) (l : Loop V) : Prop :=
  ∃ c, BoundF g m scope c ∧ ∃ f ∈ c.judged, f.refined.at_ = k ∧
    ∃ x, f.goals.fairness.clauses[i]? = some x ∧ c.Refutes f x l.run

/-- A start or a step fails, with the meaning of `ViolationR`, for the first judged request that says no. That may
be a fair one. -/
def UnsafeF (g : Graph) (m : String) (scope : Coverage) (tr : List V) (f : RefineFailure) : Prop :=
  ∃ c, BoundF g m scope c ∧ c.whole.Violation tr f

/-! ## The older semantics is unchanged -/

theorem readF_parts {g m c} (h : readF g m = .ok c) : readR g m .finite = .ok c.base ∧
    ∃ rs, rows g m = .ok (c.model, rs) ∧ c.standings = rs.map (·.brief) ∧ c.all = rs.filterMap (·.runs) ∧
      c.judged = rs.filterMap (·.fair) := by
  unfold readF at h
  split at h <;> try contradiction
  rename_i r read
  split at h <;> try contradiction
  rename_i x rs all
  cases h
  exact ⟨read, rs, all, rfl, rfl, rfl⟩

theorem boundR_of_boundF {g m scope c} (h : BoundF g m scope c) : BoundR g m .finite scope c.base :=
  ⟨(readF_parts h.1).1, h.2⟩

/-- **Projection.** Judging the fair requests never makes a model safe that was not. -/
theorem safeR_of_safeF {g m scope ks} : SafeF g m scope ks → SafeR g m .finite scope
  | ⟨c, b, safe, _⟩ => ⟨c.base, boundR_of_boundF b, safe⟩

/-- A proof of `SafeR` is the first part of `SafeF`, as it stands. -/
theorem safeF_of_safeR {g m scope c ks} (bound : BoundF g m scope c) (safe : SafeR g m .finite scope)
    (holds : ∀ k ∈ ks, ∃ f ∈ c.judged, f.refined.at_ = k ∧ c.Holds f) : SafeF g m scope ks := by
  obtain ⟨r, b, s⟩ := safe
  cases Except.ok.inj (b.1.symm.trans (readF_parts bound.1).1)
  exact ⟨c, bound, s, holds⟩

theorem safeF_nil {g m scope c} (bound : BoundF g m scope c) : SafeF g m scope [] ↔ SafeR g m .finite scope :=
  ⟨safeR_of_safeF, fun s => safeF_of_safeR bound s (by simp)⟩

/-! ## Each request is the one that the source writes -/

/-- `f` runs the map and the two actions that `q` names, and has the fairness of the spec that `q` names, on the
states of that spec. -/
structure FairRefined.Runs (f : FairRefined) (env : Env) (owner : String) (q : Request) : Prop where
  place : f.refined.at_ = q.at_
  points : entryPoints env owner q = .ok (f.refined.map, f.refined.init, f.refined.next, f.refined.image)
  table : ∃ defs linked, defsOf env = .ok defs ∧
    link env (rootsOf f.refined.map f.refined.init f.refined.next) = .ok linked ∧
    f.refined.table = { linked with defs }
  goals : f.goals.Reads env f.refined.image (fairSetting q.pending.target)

theorem fairOf_runs {env defs owner q f} (types : defsOf env = .ok defs) (h : fairOf env defs owner q = .ok f) :
    f.Runs env owner q := by
  unfold fairOf at h
  split at h <;> try contradiction
  rename_i points
  split at h <;> try contradiction
  rename_i p linked
  split at h <;> try contradiction
  rename_i x goals
  cases h
  exact ⟨rfl, points, ⟨defs, p, types, linked, rfl⟩, expansionOf_reads types goals⟩

/-- A fair request is judged exactly if it is selected, and then by what it names, under the fairness that the
model sets, and with an instance of every clause of the spec. -/
def Row.Fits (r : Row) (plan : Plan) (m : String) (x : Expansion) : Prop :=
  match r.fair with
  | none => r.owed.judged = false
  | some f => r.plain = none ∧ r.owed = .selected f.goals.instances ∧ f.goals.vacant = [] ∧
      ∃ env owner state fair, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧
        f.Runs env owner r.request ∧ leftOut plan "fairness" = .ok fair ∧ x.Reads env state fair

theorem rowWith_request {fair : Request → Row} (same : ∀ q, (fair q).request = q) (x : Obligation × Option Refined) :
    (rowWith fair x).request = x.1.request := by
  unfold rowWith
  split
  · exact same _
  · rfl

theorem rowWith_fits {fair : Request → Row} {plan m x} (fits : ∀ q, (fair q).Fits plan m x)
    (y : Obligation × Option Refined) : (rowWith fair y).Fits plan m x := by
  unfold rowWith
  split
  · exact fits _
  · rfl

/-- Every request of the source has one row, in its order, and each row fits. One is judged only without
constraints. -/
theorem rows_fits {g m plan fs x rs} (p : prepare g m = .ok (plan, fs)) (h : rows g m = .ok (x, rs)) :
    requests g m = .ok (rs.map (·.request)) ∧ (∀ r ∈ rs, r.Fits plan m x) ∧
      ((∃ r ∈ rs, r.fair.isSome) → fs = []) := by
  unfold rows at h
  split at h <;> try contradiction
  rename_i xs all
  have read := (placed_fits p all).1
  have shape : ∀ {fair : Request → Row}, (∀ q, (fair q).request = q) →
      requests g m = .ok ((xs.map (rowWith fair)).map (·.request)) := by
    intro fair same
    rw [read, List.map_map]
    exact congrArg _ (List.map_congr_left fun y _ => (rowWith_request same y).symm)
  have closed : ∀ {w : Owed} {x : Expansion}, w.judged = false →
      (∀ r ∈ xs.map (rowWith (shut w)), r.Fits plan m x) ∧
        ((∃ r ∈ xs.map (rowWith (shut w)), r.fair.isSome) → fs = []) := by
    intro w x no
    refine ⟨fun r hr => ?_, ?_⟩
    · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
      refine rowWith_fits (fair := shut w) (fun q => ?_) y
      exact no
    · rintro ⟨r, hr, yes⟩
      obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
      unfold rowWith at yes
      split at yes <;> cases yes
  split at h
  · cases h
    exact ⟨shape fun _ => rfl, closed rfl⟩
  rw [p] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i fair symmetry fairly _
  split at h
  · cases h
    exact ⟨shape fun _ => rfl, closed rfl⟩
  rename_i free
  split at h
  · cases h
    exact ⟨shape fun _ => rfl, closed rfl⟩
  split at h <;> try contradiction
  rename_i env defs owner s
  obtain ⟨reads, types⟩ := scene_reads s
  split at h <;> try contradiction
  rename_i state place
  split at h
  · cases h
    exact ⟨shape fun _ => rfl, closed rfl⟩
  rename_i x' model
  cases h
  refine ⟨shape fun q => ?_, fun r hr => ?_, fun _ => by simpa using free⟩
  · unfold judgedRow
    split
    · rfl
    · split <;> rfl
  · obtain ⟨y, _, rfl⟩ := List.mem_map.mp hr
    refine rowWith_fits (fun q => ?_) y
    unfold judgedRow
    split
    · rename_i w _
      exact (rfl : (Owed.unsupported w).judged = false)
    · rename_i f e
      split
      · rename_i none
        exact ⟨rfl, rfl, List.isEmpty_iff.mp none, env, owner, state, fair, reads, place, fairOf_runs types e, fairly,
          expansionOf_reads types model⟩
      · exact (rfl : (Owed.vacant f.goals.vacant).judged = false)

theorem prepared_of_placed {g m xs} (all : placed g m .finite = .ok xs) (some_ : xs ≠ []) :
    ∃ p, prepare g m = .ok p := by
  unfold placed at all
  split at all <;> try contradiction
  split at all
  · contradiction
  · cases all
    exact absurd rfl some_
  · split at all <;> try contradiction
    exact ⟨_, by assumption⟩

/-- The occurrences that are judged and whose spec states a fairness. -/
def FairContext.selected (c : FairContext) : List Occurrence := (c.standings.filter (·.2.judged)).map (·.1)

theorem rows_selected {plan m x} : ∀ {rs : List Row}, (∀ r ∈ rs, r.Fits plan m x) →
    (rs.filterMap (·.fair)).map (·.refined.at_) = ((rs.map (·.brief)).filter (·.2.judged)).map (·.1)
  | [], _ => rfl
  | ⟨q, w, p, none⟩ :: rs, h => by
    have one : w.judged = false := h _ List.mem_cons_self
    have more := rows_selected fun r hr => h r (List.mem_cons_of_mem _ hr)
    simp [Row.brief, one, more]
  | ⟨q, w, p, some f⟩ :: rs, h => by
    obtain ⟨_, yes, _, _, _, _, _, _, _, runs, _⟩ := h _ List.mem_cons_self
    have more := rows_selected fun r hr => h r (List.mem_cons_of_mem _ hr)
    dsimp only at yes runs
    simp [Row.brief, yes, Owed.judged, more, runs.place]

/-- **Every request of the source has one standing, in its order, and the judged ones are the selected ones.** Each
runs the map, the actions and the fairness of the spec that its request names, and has an instance of every
clause. The model has no constraints, and its fairness is the one that it sets. -/
theorem attachedF {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (h : readF g m = .ok c) :
    ∃ qs, requests g m = .ok qs ∧ qs.map (·.pending) = plan.pending ∧ c.standings.map (·.1) = qs.map (·.at_) ∧
      c.judged.map (·.refined.at_) = c.selected ∧ (c.judged ≠ [] → fs = []) ∧
      ∀ f ∈ c.judged, ∃ q ∈ qs, (q.at_, .selected f.goals.instances) ∈ c.standings ∧ f.goals.vacant = [] ∧
        ∃ env owner state fair, F0.V11.Reads plan m env owner ∧ declAt env owner = some state ∧
          f.Runs env owner q ∧ leftOut plan "fairness" = .ok fair ∧ c.model.Reads env state fair := by
  obtain ⟨_, rs, all, standings, _, judged⟩ := readF_parts h
  obtain ⟨read, fits, free⟩ := rows_fits p all
  refine ⟨_, read, (requests_pending p read).1, by simp [standings, Row.brief, Function.comp_def], ?_,
    fun some_ => free ?_, fun f hf => ?_⟩
  · rw [judged, rows_selected fits, FairContext.selected, standings]
  · obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ some_
    rw [judged] at hf
    obtain ⟨r, hr, e⟩ := List.mem_filterMap.mp hf
    exact ⟨r, hr, by rw [e]; rfl⟩
  · rw [judged] at hf
    obtain ⟨⟨q, w, r, _⟩, hr, rfl⟩ := List.mem_filterMap.mp hf
    obtain ⟨_, yes, full, rest⟩ := fits _ hr
    dsimp only at yes rest
    exact ⟨q, List.mem_map.mpr ⟨_, hr, rfl⟩, standings ▸ List.mem_map.mpr ⟨_, hr, by simp [Row.brief, yes]⟩, full,
      rest⟩

theorem readF_prepared {g m c f} (h : readF g m = .ok c) (hf : f ∈ c.judged) : ∃ p, prepare g m = .ok p := by
  obtain ⟨_, rs, all, _, _, judged⟩ := readF_parts h
  rw [judged] at hf
  obtain ⟨r, hr, _⟩ := List.mem_filterMap.mp hf
  unfold rows at all
  split at all <;> try contradiction
  rename_i xs placed
  refine prepared_of_placed placed ?_
  rintro rfl
  simp at all
  obtain ⟨_, rfl⟩ := all
  cases hr

/-- No two judged requests have the same place. -/
theorem judged_distinctF {g m c} (h : readF g m = .ok c) : (c.judged.map (·.refined.at_)).Nodup := by
  by_cases none : c.judged = []
  · simp [none]
  obtain ⟨f, hf⟩ := List.exists_mem_of_ne_nil _ none
  obtain ⟨⟨plan, fs⟩, p⟩ := readF_prepared h hf
  obtain ⟨qs, read, _, places, picked, _⟩ := attachedF p h
  rw [picked]
  exact (places ▸ requests_distinct p read : (c.standings.map (·.1)).Nodup).sublist (List.filter_sublist.map _)

theorem unique_of_nodup {α β} {f : α → β} : ∀ {xs : List α}, (xs.map f).Nodup → ∀ {a b}, a ∈ xs → b ∈ xs →
    f a = f b → a = b
  | x :: xs, h, a, b, ha, hb, same => by
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp ha with rfl | ha <;> rcases List.mem_cons.mp hb with rfl | hb
    · rfl
    · exact (h.1 (List.mem_map.mpr ⟨_, by assumption, same.symm⟩)).elim
    · exact (h.1 (List.mem_map.mpr ⟨_, by assumption, same⟩)).elim
    · exact unique_of_nodup h.2 ha hb same

/-- So a place names one of them. -/
theorem judged_uniqueF {g m c i j} (h : readF g m = .ok c) (hi : i ∈ c.judged) (hj : j ∈ c.judged)
    (same : i.refined.at_ = j.refined.at_) : i = j := unique_of_nodup (judged_distinctF h) hi hj same

/-! ## What a fair request that holds says -/

/-- A behavior of the spec: it starts in a start, and each step is one of its `next` or leaves the state as it is. -/
def Refined.Behaves (r : Refined) (τ : Nat → V) : Prop :=
  (∃ vs, r.starts = .ok vs ∧ τ 0 ∈ vs) ∧ ∀ n, τ (n + 1) = τ n ∨ ∃ ws, r.after (τ n) = .ok ws ∧ τ (n + 1) ∈ ws

theorem reached_within {s : StepContext} (free : s.context.constraints = []) {v} (h : Reached s.context.base v) :
    s.context.Within v := by
  induction h with
  | start raw => exact .start raw (by simp [Context.lets_none, Context.filters, free, Program.admits, Program.meets])
  | step _ raw ih =>
    refine .step ih raw ?_
    simp [Context.lets, Context.filters, Context.steps, free, Program.admits, Program.meets]

/-- **Every fair behavior of the model is, seen through the map, a fair behavior of the spec.** That is what the
engine means by the request: its starts, its steps, and every clause of its fairness. -/
theorem FairContext.Holds.behaves {c : FairContext} {f} (h : c.Holds f)
    (free : c.base.steps.context.constraints = []) {σ} (b : c.program.Behaves σ) (fair : c.model.fairness.Fair σ) :
    ∃ τ, f.refined.Follows σ τ ∧ f.refined.Behaves τ ∧ f.goals.fairness.Fair τ := by
  have image : ∀ n, ∃ a, f.refined.imageOf (σ n) = .ok a := fun n =>
    let ⟨a, e, _⟩ := h.goals _ (b.reached n)
    ⟨a, e⟩
  refine ⟨fun n => (image n).choose, fun n => (image n).choose_spec, ⟨?_, fun n => ?_⟩,
    h.keeps σ b fair _ fun n => (image n).choose_spec⟩
  · obtain ⟨a, ws, vs, look, starts, yes⟩ := Refined.opens_ok (h.safety.starts _ b.1)
    cases (Refined.look_ok.mp look).1.symm.trans (image 0).choose_spec
    exact ⟨vs, starts, mem_iff.mp yes.symm⟩
  · rcases b.2 n with stays | goes
    · left
      exact Res.ok.inj ((image (n + 1)).choose_spec.symm.trans
        ((congrArg f.refined.imageOf stays).trans (image n).choose_spec))
    · obtain ⟨a, ws, a', us, source, target, yes⟩ :=
        Refined.moves_ok (h.safety.steps ⟨σ n, σ (n + 1)⟩ ⟨reached_within free (b.reached n), goes⟩)
      obtain ⟨from_, after⟩ := Refined.look_ok.mp source
      cases from_.symm.trans (image n).choose_spec
      cases (Refined.look_ok.mp target).1.symm.trans (image (n + 1)).choose_spec
      rcases Bool.or_eq_true _ _ |>.mp yes.symm with same | mem
      · exact .inl (same_iff.mp same).symm
      · exact .inr ⟨ws, after, mem_iff.mp mem⟩

/-- And there is such a behavior through every reachable state, so what holds is not empty. -/
theorem FairContext.Holds.through {c : FairContext} {f} (h : c.Holds f) {v} (r : Reached c.program v) :
    ∃ σ n, c.program.Behaves σ ∧ c.model.fairness.Fair σ ∧ σ n = v := by
  obtain ⟨τ, start, runs, fair⟩ := h.closed v r
  obtain ⟨σ, n, b, same⟩ := r.behaves start runs
  exact ⟨σ, n, b, (Fairness.fair_shift same).mpr fair, by rw [← start, ← same, Nat.add_zero]⟩

theorem SafeF.inhabited {g m scope ks} (h : SafeF g m scope ks) : ∃ c, BoundF g m scope c ∧ c.program.starts ≠ [] := by
  obtain ⟨c, b, _⟩ := h
  exact ⟨c, b, readC_starts (readS_context (readR_steps (readF_parts b.1).1))⟩

/-! ## Never both -/

/-- No request holds and has a fair behavior that breaks a clause of its spec. -/
theorem exclusiveF {g m scope scope' ks k i l} (safe : SafeF g m scope ks) (mem : k ∈ ks) :
    ¬ ViolationF g m scope' k i l := by
  rintro ⟨d, hd, e, he, place, x, clause, bad⟩
  obtain ⟨c, hc, _, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  obtain ⟨f, hf, place', h⟩ := holds k mem
  cases judged_uniqueF hc.1 he hf (place.trans place'.symm)
  obtain ⟨τ, follows, _, no⟩ := bad.fails
  exact no (h.keeps _ bad.behaves bad.fair τ follows x (List.mem_of_getElem? clause))

/-- What a judged request runs has the place of that request, and is either one without fairness or a fair one. -/
theorem all_from {g m c r} (h : readF g m = .ok c) (hr : r ∈ c.all) :
    r ∈ c.base.refined ∨ ∃ f ∈ c.judged, f.refined = r := by
  obtain ⟨base, rs, all, _, runs, judged⟩ := readF_parts h
  obtain ⟨_, xs, placed, _, refined⟩ := readR_parts base
  rw [runs] at hr
  obtain ⟨y, hy, e⟩ := List.mem_filterMap.mp hr
  unfold Row.runs at e
  cases plain : y.plain with
  | none =>
    rw [plain, Option.none_or, Option.map_eq_some_iff] at e
    obtain ⟨f, fair, rfl⟩ := e
    exact .inr ⟨f, judged ▸ List.mem_filterMap.mpr ⟨y, hy, fair⟩, rfl⟩
  | some r' =>
    rw [plain, Option.some_or] at e
    cases e
    left
    have from_ : ∀ {fair : Request → Row}, (∀ q, (fair q).plain = none) → y ∈ xs.map (rowWith fair) →
        r ∈ c.base.refined := by
      intro fair no hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
      unfold rowWith at plain
      split at plain
      · rw [no] at plain
        cases plain
      · exact refined ▸ List.mem_filterMap.mpr ⟨x, hx, plain⟩
    unfold rows at all
    rw [placed] at all
    generalize c.model = model at all
    dsimp only at all
    split at all
    · cases all
      exact from_ (fun _ => rfl) hy
    split at all <;> try contradiction
    split at all <;> try contradiction
    split at all
    · cases all
      exact from_ (fun _ => rfl) hy
    split at all
    · cases all
      exact from_ (fun _ => rfl) hy
    split at all <;> try contradiction
    split at all <;> try contradiction
    split at all
    · cases all
      exact from_ (fun _ => rfl) hy
    · cases all
      refine from_ (fun q => ?_) hy
      unfold judgedRow
      split
      · rfl
      · split <;> rfl

/-- Nor has a safe model a start or a step that fails, but for a fair request that is not among those that
hold. -/
theorem exclusiveF_steps {g m scope scope' ks tr f} (safe : SafeF g m scope ks) (bad : UnsafeF g m scope' tr f) :
    f.at_ ∉ ks ∧ ∃ d, readF g m = .ok d ∧ f.at_ ∈ d.selected := by
  obtain ⟨d, hd, bad⟩ := bad
  obtain ⟨c, hc, older, holds⟩ := safe
  cases Except.ok.inj (hc.1.symm.trans hd.1)
  -- The request that fails is a judged one, and does not hold.
  have failing : ∃ r ∈ d.all, r.at_ = f.at_ ∧ ¬ r.Holds d.base.steps := by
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
  rcases all_from hc.1 hr with plain | ⟨j, hj, rfl⟩
  · exact absurd (older.2 r plain) fails
  · refine ⟨fun mem => ?_, d, hc.1, ?_⟩
    · obtain ⟨i, hi, at_, h⟩ := holds _ mem
      cases judged_uniqueF hc.1 hi hj (at_.trans place.symm)
      exact fails h.safety
    · obtain ⟨⟨plan, fs⟩, p⟩ := readF_prepared hc.1 hj
      obtain ⟨_, _, _, _, picked, _⟩ := attachedF p hc.1
      exact picked ▸ List.mem_map.mpr ⟨j, hj, place⟩

/-- A reachable state from which no fair behavior goes on leaves every fair request without a proof. -/
theorem FairContext.unclosed {c : FairContext} {v} (r : Reached c.program v) (no : ¬ c.temporal.Continues v) :
    ∀ f, ¬ c.Holds f := fun _ h => no (h.closed v r)

/-- A request that is not judged neither holds nor fails. -/
theorem unjudgedF {g m c k} (h : readF g m = .ok c) (no : k ∉ c.selected) :
    (∀ scope ks, k ∈ ks → ¬ SafeF g m scope ks) ∧ ∀ scope i l, ¬ ViolationF g m scope k i l := by
  have none : ∀ f ∈ c.judged, f.refined.at_ ≠ k := by
    intro f hf e
    obtain ⟨⟨plan, fs⟩, p⟩ := readF_prepared h hf
    obtain ⟨_, _, _, _, picked, _⟩ := attachedF p h
    exact no (picked ▸ List.mem_map.mpr ⟨f, hf, e⟩)
  constructor
  · rintro scope ks mem ⟨d, hd, _, holds⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    obtain ⟨f, hf, e, _⟩ := holds k mem
    exact none f hf e
  · rintro scope i l ⟨d, hd, f, hf, e, _⟩
    cases Except.ok.inj (h.symm.trans hd.1)
    exact none f hf e

/-! ## Temporal formulas with finite binders, shared by `V11Behavior` and `V11Two` -/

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

end F0.V11
