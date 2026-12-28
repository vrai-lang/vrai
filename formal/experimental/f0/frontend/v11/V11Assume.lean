import V11Refine
import V11AssumeEval

/-!
# Models that check only their assumptions

A model with a list of assumptions and no `spec`, `init` or `next` has no states. The state semantics refuses it, and
that does not change. Here `readA` reads it without the state loader, and its result says nothing about states:
no trace, no start and no safety.

As in the Rust lowering and engine (`lower.rs::no_states`, `search.rs::assumptions`):

- the list is not empty. Beside it a model may have atom domains, constants and `expect`, and nothing else;
- each entry names a `fn() -> Bool`. An entry that is there twice is two assumptions;
- they are evaluated in list order, in no state, and the first that is false or undefined decides.

There are two results. `AssumeA` is what the evaluator of `V11Core` comes to, where exhausted fuel or a set past its
budget is a gap, and a gap in an assumption that has to be evaluated is no result. `AssumeU` is what the source means
by `evalU`, where a range and `maps` have no budget. Every `AssumeA` is an `AssumeU` (`AssumeA.meant`), so the second
only adds results where the first has none. Fuel and sets of subsets are gaps in both.

This file is a part of the statement. What checks a proposal is in `V11AssumeCert`, and nothing here may
import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading

/-! ## Reading the source -/

/-- What the source asks of a model without states. -/
structure Asked where
  /-- The canonical position of `assumptions`. -/
  position : Nat
  /-- The names in the list, in its order. -/
  names : List String
  /-- The canonical position of `expect`. It says what a test suite expects, and no result covers it. -/
  expect : Option Nat

/-- The entries that a model without states may have. Any other would check nothing, so it is refused. -/
def stateless : ModelEntry → Except String Unit
  | .atoms .. | .const .. => .ok ()
  | .set k .. => if k.text == "assumptions" || k.text == "expect" then .ok ()
      else .error ("no states for " ++ k.text)
  | .spec .. => .error "no states for spec"
  | .refines .. => .error "no states for refines"
  | .type .. => .error "no states for a handler"

/-- The forms of `expect` that the Rust lowering takes from a model without states: `ok`, `deadlock`,
`invariant`, `assumption` and `assumption(f)` for a listed `f`. -/
def expects (names : List String) : Expr → Bool
  | .mk (.call c [.mk none a]) _ =>
    (SourceSem.bare c).any (·.text == "assumption") && (SourceSem.bare a).any fun f => names.contains f.text
  | e => (SourceSem.bare e).any fun x => ["ok", "deadlock", "invariant", "assumption"].contains x.text

def namesOf : List Expr → Except String (List String)
  | [] => .ok []
  | e :: es => match SourceSem.bare e with
    | none => .error "assumption name"
    | some x => match namesOf es with
      | .ok xs => .ok (x.text :: xs)
      | .error w => .error w

/-- Read the settings of a model without states. Every entry is looked at before anything is projected. -/
def asks (es : List ModelEntry) : Except String Asked := do
  es.forM stateless
  let some (position, v, _) := settingAt es "assumptions" | throw "no assumptions"
  let names ← namesOf (listOf v)
  if names.isEmpty then throw "no assumptions"
  match settingAt es "expect" with
  | none => return ⟨position, names, none⟩
  | some (i, e, _) => do
    unless expects names e do throw "expect without states"
    return ⟨position, names, some i⟩

/-! ## Binding -/

/-- One entry of the list: where it is, the function that it names, and its place in the function table. -/
structure Assumption where
  at_ : Occurrence
  name : String
  pred : Nat
  deriving DecidableEq

structure AssumeContext where
  prog : Prog
  /-- Every entry in list order, repeated ones too. -/
  assumptions : List Assumption
  expect : Option Nat

/-- The entries from place `k` on. A name that is no `fn() -> Bool` refuses the model. -/
def bindFrom (env : Env) (i : Nat) : Nat → List String → M (List Assumption)
  | _, [] => .ok []
  | k, x :: xs => match functionNamed env "" x with
    | .error w => .error w
    | .ok f => match bindFrom env i (k + 1) xs with
      | .error w => .error w
      | .ok rest => .ok (⟨⟨i, k⟩, x, f⟩ :: rest)

/-- The assumptions as entry points of the linker. -/
def rootsA (as : List Assumption) : List (Bool × Nat) := as.map fun a => (false, a.pred)

/-- What `loadWith` does before it looks for a state, on the entries as written: the constants, then their
ranges, then the functions. Nothing is evaluated here but the constants. -/
def loadA (source : Graph) (all : List Item) (es : List ModelEntry) (q : Asked) : Load AssumeContext := do
  let items := all.filter (!isTest ·)
  Load.of (orderedFiles source)
  Load.of (ofRes (itemsRead items))
  let (gs, env) ← environment items es
  let defs ← Load.of (defsOf env)
  constBounds defs gs env.consts
  let as ← Load.of (bindFrom env q.position 0 q.names)
  let linked ← Load.of (linkModel env (rootsA as))
  return ⟨{ linked with defs }, as, q.expect⟩

/-- The entry point for models that check only their assumptions. It links and composes as `prepare` does, and
does not ask the state loader. -/
def readA (g : Graph) (m : String) : Except Refusal AssumeContext :=
  let paths := g.files.map (·.path)
  if !(paths.contains g.entry && distinct paths && g.models.contains m && distinct g.models) then
    .error (.admission "graph identity") else
  match canonical g m with
  | .error e => .error (.admission e)
  | .ok (_, _, items, es) => match asks es with
    | .error e => .error (.admission e)
    | .ok q => match loadA g items es q with
      | .ok c => .ok c
      | .gap w => .error (.gap w)
      | .stop w => .error (.stop w)

/-! ## Results -/

/-- What the assumptions of a model come to. An index is a place in the list, from 0. -/
inductive AssumeOutcome where
  /-- There are some, and all are true. -/
  | assumptionsChecked
  /-- Those before this one are true, and it is false. -/
  | assumptionFalse (index : Nat)
  /-- Those before this one are true, and it is undefined. -/
  | assumptionFault (index : Nat)
  deriving DecidableEq

/-- What one assumption evaluates to, in no state, under the budgets of `V11Core`. -/
def AssumeContext.answer (c : AssumeContext) (a : Assumption) : Pred :=
  predOf (eval c.prog budget [] (.call a.pred []))

/-- What it means, in no state: a range and `maps` have all their elements, however many. -/
def AssumeContext.answerU (c : AssumeContext) (a : Assumption) : Pred :=
  predOf (evalU c.prog budget [] (.call a.pred []))

/-! `ans` says what an assumption comes to, and is one of the two above. -/

/-- The entry at place `i` comes to `v`. -/
def AtBy (ans : Assumption → Pred) (as : List Assumption) (i : Nat) (v : Verdict) : Prop :=
  ∃ a, as[i]? = some a ∧ ans a = .verdict v

/-- The entries before place `i` are true. -/
def BeforeBy (ans : Assumption → Pred) (as : List Assumption) (i : Nat) : Prop :=
  ∀ j, j < i → AtBy ans as j .holds

def GivesBy (ans : Assumption → Pred) (as : List Assumption) : AssumeOutcome → Prop
  | .assumptionsChecked => as ≠ [] ∧ BeforeBy ans as as.length
  | .assumptionFalse i => BeforeBy ans as i ∧ AtBy ans as i .fails
  | .assumptionFault i => BeforeBy ans as i ∧ AtBy ans as i .faults

def AssumeContext.At (c : AssumeContext) : Nat → Verdict → Prop := AtBy c.answer c.assumptions
def AssumeContext.Before (c : AssumeContext) : Nat → Prop := BeforeBy c.answer c.assumptions
def AssumeContext.Gives (c : AssumeContext) : AssumeOutcome → Prop := GivesBy c.answer c.assumptions

def AssumeContext.AtU (c : AssumeContext) : Nat → Verdict → Prop := AtBy c.answerU c.assumptions
def AssumeContext.BeforeU (c : AssumeContext) : Nat → Prop := BeforeBy c.answerU c.assumptions
def AssumeContext.GivesU (c : AssumeContext) : AssumeOutcome → Prop := GivesBy c.answerU c.assumptions

/-- The model is read as one without states, and the evaluator finds `out` under its budgets. -/
def AssumeA (g : Graph) (m : String) (out : AssumeOutcome) : Prop :=
  ∃ c, readA g m = .ok c ∧ c.Gives out

/-- The model is read as one without states, and `out` is what its assumptions mean. -/
def AssumeU (g : Graph) (m : String) (out : AssumeOutcome) : Prop :=
  ∃ c, readA g m = .ok c ∧ c.GivesU out

/-! ## There is at most one result -/

theorem AtBy.unique {ans as i v w} (a : AtBy ans as i v) (b : AtBy ans as i w) : v = w := by
  obtain ⟨x, hx, ax⟩ := a
  obtain ⟨y, hy, ay⟩ := b
  cases hx.symm.trans hy
  cases ax.symm.trans ay
  rfl

theorem AtBy.lt {ans as i v} (a : AtBy ans as i v) : i < as.length := by
  obtain ⟨_, h, _⟩ := a
  exact (List.getElem?_eq_some_iff.mp h).1

/-- A result that stops at `i` does not stop at another place, or for another reason. -/
theorem BeforeBy.first_unique {ans as i j v w} (a : BeforeBy ans as i) (b : AtBy ans as i v)
    (a' : BeforeBy ans as j) (b' : AtBy ans as j w) (hv : v ≠ .holds) (hw : w ≠ .holds) : i = j ∧ v = w := by
  rcases Nat.lt_trichotomy i j with h | rfl | h
  · exact absurd (b.unique (a' i h)) hv
  · exact ⟨rfl, b.unique b'⟩
  · exact absurd (b'.unique (a j h)) hw

theorem GivesBy.unique {ans as x y} (a : GivesBy ans as x) (b : GivesBy ans as y) : x = y := by
  cases x <;> cases y
  · rfl
  · exact absurd (b.2.unique (a.2 _ b.2.lt)) nofun
  · exact absurd (b.2.unique (a.2 _ b.2.lt)) nofun
  · exact absurd (a.2.unique (b.2 _ a.2.lt)) nofun
  · rw [(a.1.first_unique a.2 b.1 b.2 nofun nofun).1]
  · exact absurd (a.1.first_unique a.2 b.1 b.2 nofun nofun).2 nofun
  · exact absurd (a.2.unique (b.2 _ a.2.lt)) nofun
  · exact absurd (a.1.first_unique a.2 b.1 b.2 nofun nofun).2 nofun
  · rw [(a.1.first_unique a.2 b.1 b.2 nofun nofun).1]

theorem assumeA_unique {g m x y} (a : AssumeA g m x) (b : AssumeA g m y) : x = y := by
  obtain ⟨c, r, h⟩ := a
  obtain ⟨d, s, k⟩ := b
  cases Except.ok.inj (r.symm.trans s)
  exact GivesBy.unique h k

theorem assumeU_unique {g m x y} (a : AssumeU g m x) (b : AssumeU g m y) : x = y := by
  obtain ⟨c, r, h⟩ := a
  obtain ⟨d, s, k⟩ := b
  cases Except.ok.inj (r.symm.trans s)
  exact GivesBy.unique h k

/-- An entry without a verdict, after entries that are true, leaves the list without a result. -/
theorem BeforeBy.unverified {ans as i a g} (before : BeforeBy ans as i) (here : as[i]? = some a)
    (gap : ans a = .gap g) : ∀ o, ¬ GivesBy ans as o := by
  have none : ∀ v, ¬ AtBy ans as i v := by
    rintro v ⟨b, hb, e⟩
    cases here.symm.trans hb
    cases gap.symm.trans e
  have inside := (List.getElem?_eq_some_iff.mp here).1
  have stops : ∀ {j v}, BeforeBy ans as j → AtBy ans as j v → v ≠ .holds → False := by
    intro j v first at_ bad
    rcases Nat.lt_trichotomy i j with h | rfl | h
    · exact none _ (first i h)
    · exact none _ at_
    · exact bad (at_.unique (before j h))
  intro o h
  cases o with
  | assumptionsChecked => exact none _ (h.2 i inside)
  | assumptionFalse => exact stops h.1 h.2 nofun
  | assumptionFault => exact stops h.1 h.2 nofun

/-! ## What the evaluator finds is what the source means -/

theorem AtBy.mono {ans ans' as i v} (h : ∀ a v, ans a = .verdict v → ans' a = .verdict v) (k : AtBy ans as i v) :
    AtBy ans' as i v := by
  obtain ⟨a, here, is⟩ := k
  exact ⟨a, here, h a v is⟩

theorem GivesBy.mono {ans ans' as o} (h : ∀ a v, ans a = .verdict v → ans' a = .verdict v)
    (k : GivesBy ans as o) : GivesBy ans' as o := by
  cases o with
  | assumptionsChecked => exact ⟨k.1, fun j hj => (k.2 j hj).mono h⟩
  | assumptionFalse => exact ⟨fun j hj => (k.1 j hj).mono h, k.2.mono h⟩
  | assumptionFault => exact ⟨fun j hj => (k.1 j hj).mono h, k.2.mono h⟩

theorem AssumeContext.answer_meant {c : AssumeContext} {a v} (h : c.answer a = .verdict v) :
    c.answerU a = .verdict v := by
  unfold AssumeContext.answer at h
  unfold AssumeContext.answerU
  rcases eval_under (p := c.prog) (n := budget) (env := []) (e := .call a.pred []) with ⟨g, k⟩ | k
  · rw [k] at h
    cases h
  · rw [← k]
    exact h

/-- **Agreement.** A result under the budgets is the result that the source means, a failure at its place included. -/
theorem AssumeA.meant {g m out} (h : AssumeA g m out) : AssumeU g m out := by
  obtain ⟨c, r, k⟩ := h
  exact ⟨c, r, GivesBy.mono (fun _ _ => AssumeContext.answer_meant) k⟩

/-! ## The loop of the engine -/

/-- The first entry from place `k` on that is not true, as `search.rs::assumptions` finds it. `none` is none, and a
gap before it is no answer. Later entries are not evaluated. -/
def AssumeContext.scan (c : AssumeContext) : Nat → List Assumption → Res (Option AssumeOutcome)
  | _, [] => .ok none
  | k, a :: as => match c.answer a with
    | .verdict .holds => c.scan (k + 1) as
    | .verdict .fails => .ok (some (.assumptionFalse k))
    | .verdict .faults => .ok (some (.assumptionFault k))
    | .gap g => .gap g

/-- The result of the model, or the gap that leaves it without one. -/
def AssumeContext.judge (c : AssumeContext) : Res AssumeOutcome :=
  match c.assumptions with
  | [] => .gap (.frame "no assumptions")
  | as => match c.scan 0 as with
    | .ok none => .ok .assumptionsChecked
    | .ok (some o) => .ok o
    | .fault => .fault
    | .gap g => .gap g

theorem AssumeContext.scan_sound {c : AssumeContext} : ∀ {as k done r}, c.assumptions = done ++ as →
    done.length = k → c.Before k → c.scan k as = .ok r →
    match (motive := Option AssumeOutcome → Prop) r with
    | none => c.Before c.assumptions.length
    | some o => c.Gives o
  | [], k, done, r, all, len, before, h => by
    cases h
    show c.Before c.assumptions.length
    rw [all, List.append_nil, len]
    exact before
  | a :: as, k, done, r, all, len, before, h => by
    have here : c.assumptions[k]? = some a := by
      rw [all, ← len]
      simp
    unfold AssumeContext.scan at h
    split at h
    · rename_i e
      refine scan_sound (done := done ++ [a]) (by simp [all]) (by simp [len]) (fun j hj => ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact before j hj
      · exact ⟨a, here, e⟩
    · rename_i e
      cases h
      exact ⟨before, a, here, e⟩
    · rename_i e
      cases h
      exact ⟨before, a, here, e⟩
    · cases h

theorem AssumeContext.judge_sound {c : AssumeContext} {o} (h : c.judge = .ok o) : c.Gives o := by
  unfold AssumeContext.judge at h
  split at h
  · cases h
  · rename_i as some
    have start : c.Before 0 := fun j hj => absurd hj (Nat.not_lt_zero j)
    split at h
    · rename_i e
      cases h
      exact ⟨some, c.scan_sound (done := []) rfl rfl start e⟩
    · rename_i o' e
      cases h
      exact c.scan_sound (done := []) rfl rfl start e
    · cases h
    · cases h

/-- An entry that the loop meets after true ones, and that has no verdict, stops it. -/
theorem AssumeContext.scan_gap {c : AssumeContext} : ∀ {as k done g}, c.assumptions = done ++ as →
    done.length = k → c.Before k → c.scan k as = .gap g → ∃ i a, c.Before i ∧ c.assumptions[i]? = some a ∧
      c.answer a = .gap g
  | [], _, _, _, _, _, _, h => by cases h
  | a :: as, k, done, g, all, len, before, h => by
    have here : c.assumptions[k]? = some a := by
      rw [all, ← len]
      simp
    unfold AssumeContext.scan at h
    split at h
    · rename_i e
      refine scan_gap (done := done ++ [a]) (by simp [all]) (by simp [len]) (fun j hj => ?_) h
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
      · exact before j hj
      · exact ⟨a, here, e⟩
    · cases h
    · cases h
    · cases h
      exact ⟨k, a, before, here, by assumption⟩

theorem AssumeContext.scan_fault {c : AssumeContext} : ∀ {as k}, c.scan k as ≠ .fault
  | [], _ => nofun
  | a :: as, k => by
    unfold AssumeContext.scan
    split
    · exact scan_fault
    · nofun
    · nofun
    · nofun

/-- **A gap is no result.** Whether it is fuel, a budget or a construct without a meaning, no outcome holds. -/
theorem AssumeContext.unverified {c : AssumeContext} {i a g} (before : c.Before i)
    (here : c.assumptions[i]? = some a) (gap : c.answer a = .gap g) : ∀ o, ¬ c.Gives o :=
  BeforeBy.unverified before here gap

/-- The loop and the meaning agree: it gives exactly the outcomes that hold. -/
theorem AssumeContext.judge_iff {c : AssumeContext} {o} : c.judge = .ok o ↔ c.Gives o := by
  refine ⟨judge_sound, fun h => ?_⟩
  cases e : c.judge with
  | ok o' => rw [GivesBy.unique (judge_sound e) h]
  | fault =>
    unfold AssumeContext.judge at e
    split at e
    · cases e
    · split at e
      · cases e
      · cases e
      · rename_i k; exact absurd k scan_fault
      · cases e
  | gap g =>
    unfold AssumeContext.judge at e
    split at e
    · rename_i none
      cases o with
      | assumptionsChecked => exact absurd none h.1
      | assumptionFalse | assumptionFault =>
        have := h.2.lt
        simp [none] at this
    · split at e
      · cases e
      · cases e
      · cases e
      · rename_i k
        cases e
        obtain ⟨i, a, before, here, gap⟩ :=
          scan_gap (done := []) rfl rfl (fun j hj => absurd hj (Nat.not_lt_zero j)) k
        exact absurd h (unverified before here gap o)

/-- What the state loader makes of the same list on the same table. -/
def AssumeOutcome.stop : AssumeOutcome → Load Unit
  | .assumptionsChecked => .ok ()
  | .assumptionFalse i => .stop (.assumptionFalse i)
  | .assumptionFault i => .stop (.assumptionFault i)

theorem AssumeContext.scan_loader {c : AssumeContext} : ∀ {as k r}, c.scan k as = .ok r →
    F0.V11.assumptions c.prog k (as.map (·.pred)) = (r.getD .assumptionsChecked).stop
  | [], _, _, h => by cases h; rfl
  | a :: as, k, r, h => by
    simp only [AssumeContext.scan, AssumeContext.answer] at h
    simp only [List.map_cons, F0.V11.assumptions]
    generalize eval c.prog budget [] (.call a.pred []) = x at h
    unfold predOf at h
    split at h
    · rename_i e
      split at e <;> cases e
      exact scan_loader h
    · rename_i e
      split at e <;> cases e
      cases h
      rfl
    · rename_i e
      split at e <;> cases e
      cases h
      rfl
    · cases h

/-- **The order and the indices are those of `V11System.assumptions`**, which the state semantics uses. -/
theorem AssumeContext.gives_loader {c : AssumeContext} {o} (h : c.Gives o) :
    F0.V11.assumptions c.prog 0 (c.assumptions.map (·.pred)) = o.stop := by
  have j := judge_iff.mpr h
  unfold AssumeContext.judge at j
  split at j
  · cases j
  · split at j <;> cases j <;> rename_i e <;> exact scan_loader e

/-! ## Each assumption is what the source names -/

/-- What the reader found on the way to `c`. -/
structure ReadsA (g : Graph) (m : String) (c : AssumeContext) (q : Asked) (env : Env) : Prop where
  source : ∃ linked flat items es, canonical g m = .ok (linked, flat, items, es) ∧ asks es = .ok q ∧
    (itemsRead (items.filter (!isTest ·)) = .ok ()) ∧ ∃ gs, environment (items.filter (!isTest ·)) es = .ok (gs, env)
  bound : bindFrom env q.position 0 q.names = .ok c.assumptions
  table : ∃ defs linked, defsOf env = .ok defs ∧ link env (rootsA c.assumptions) = .ok linked ∧
    c.prog = { linked with defs }
  expect : c.expect = q.expect

theorem readA_reads {g m c} (h : readA g m = .ok c) : ∃ q env, ReadsA g m c q env := by
  unfold readA at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i linked flat items es found
  split at h <;> try contradiction
  rename_i q asked
  split at h <;> try contradiction
  rename_i d loaded
  cases h
  unfold loadA at loaded
  obtain ⟨_, _, h⟩ := Load.bind_ok loaded
  obtain ⟨_, items', h⟩ := Load.bind_ok h
  obtain ⟨⟨gs, env⟩, scope, h⟩ := Load.bind_ok h
  obtain ⟨defs, types, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨as, named, h⟩ := Load.bind_ok h
  obtain ⟨linked', table, h⟩ := Load.bind_ok h
  cases h
  exact ⟨q, env, ⟨linked, flat, items, es, found, asked, ofRes_ok items', gs, scope⟩, Load.of_ok named,
    ⟨defs, linked', Load.of_ok types, linkModel_link (Load.of_ok table), rfl⟩, rfl⟩

theorem bindFrom_ok {env i} : ∀ {k xs as}, bindFrom env i k xs = .ok as → as.map (·.name) = xs ∧
    as.map (·.at_) = (List.range' k xs.length).map (⟨i, ·⟩) ∧ ∀ a ∈ as, functionNamed env "" a.name = .ok a.pred
  | _, [], _, h => by cases h; exact ⟨rfl, rfl, by simp⟩
  | k, x :: xs, as, h => by
    unfold bindFrom at h
    split at h <;> try contradiction
    rename_i f one
    split at h <;> try contradiction
    rename_i rest more
    cases h
    obtain ⟨names, places, all⟩ := bindFrom_ok more
    refine ⟨by rw [List.map_cons, names], by simp [List.range'_succ, places], fun a ha => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · exact one
    · exact all a ha

/-- The entry for `e` in a compiled table is what its declaration compiles to. -/
def Compiled (env : Env) (done : List (Entry × (Core ⊕ Act))) : Prop :=
  ∀ i x, ((false, i), x) ∈ done → ∃ f b, nth env.funcs i = some f ∧ compileFn env f = .ok b ∧ x = .inl b

theorem sameEntry_iff {a b : Entry} : sameEntry a b = true ↔ a = b := by
  obtain ⟨a, i⟩ := a
  obtain ⟨b, j⟩ := b
  simp [sameEntry]

theorem reached_ok {env} : ∀ {n es done out}, reached env n es done = .ok out → Compiled env done →
    Compiled env out ∧ (∀ x ∈ done, x ∈ out) ∧ ∀ e ∈ es, ∃ x, (e, x) ∈ out
  | n, [], done, out, h, all => by
    have : out = done := by cases n <;> (cases h; rfl)
    subst this
    exact ⟨all, fun _ h => h, by simp⟩
  | 0, _ :: _, _, _, h, _ => by cases h
  | n + 1, e :: rest, done, out, h, all => by
    simp only [reached, Bind.bind, Except.bind] at h
    split at h
    · rename_i seen
      obtain ⟨good, keep, found⟩ := reached_ok h all
      refine ⟨good, keep, fun e' he => ?_⟩
      rcases List.mem_cons.mp he with rfl | he
      · obtain ⟨⟨e'', x⟩, mem, same⟩ := List.any_eq_true.mp seen
        cases sameEntry_iff.mp same
        exact ⟨x, keep _ mem⟩
      · exact found e' he
    · obtain ⟨b, i⟩ := e
      cases b with
      | true =>
        simp only [↓reduceIte] at h
        split at h <;> try contradiction
        split at h <;> try contradiction
        obtain ⟨good, keep, found⟩ := reached_ok h (by
          intro j x hx
          rcases List.mem_cons.mp hx with hx | hx
          · cases hx
          · exact all j x hx)
        refine ⟨good, fun x hx => keep x (List.mem_cons_of_mem _ hx), fun e' he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨_, keep _ List.mem_cons_self⟩
        · exact found e' (List.mem_append_right _ he)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        split at h <;> try contradiction
        rename_i f decl
        split at h <;> try contradiction
        rename_i b body
        obtain ⟨good, keep, found⟩ := reached_ok h (by
          intro j x hx
          rcases List.mem_cons.mp hx with hx | hx
          · cases hx
            exact ⟨f, b, decl, body, rfl⟩
          · exact all j x hx)
        refine ⟨good, fun x hx => keep x (List.mem_cons_of_mem _ hx), fun e' he => ?_⟩
        rcases List.mem_cons.mp he with rfl | he
        · exact ⟨_, keep _ List.mem_cons_self⟩
        · exact found e' (List.mem_append_right _ he)

theorem nth_eq {α} : ∀ {xs : List α} {i}, nth xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => by simp only [nth, List.getElem?_cons_succ]; exact nth_eq

/-- An entry point of the linker has the body of its own declaration in the table. -/
theorem link_body {env roots p i} (h : link env roots = .ok p) (root : (false, i) ∈ roots) :
    ∃ f b, nth env.funcs i = some f ∧ compileFn env f = .ok b ∧ nth p.funcs i = some b := by
  simp only [link, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i done e
  cases h
  obtain ⟨good, _, found⟩ := reached_ok e (by intro _ _ h; cases h)
  obtain ⟨x, mem⟩ := found _ root
  have some : (done.find? (sameEntry (false, i) ·.1)).isSome = true :=
    List.find?_isSome.mpr ⟨_, mem, sameEntry_iff.mpr rfl⟩
  obtain ⟨⟨e', y⟩, first⟩ := Option.isSome_iff_exists.mp some
  have same := List.find?_some first
  dsimp only at same
  cases sameEntry_iff.mp same
  obtain ⟨f, b, decl, body, rfl⟩ := good i y (List.mem_of_find?_eq_some first)
  have inside : i < env.funcs.length := (List.getElem?_eq_some_iff.mp (nth_eq ▸ decl)).1
  refine ⟨f, b, decl, body, ?_⟩
  simp [nth_eq, inside, first]

/-- **The assumptions are those of the source**, all of them, in its order and at its places. Each is the
function without parameters that its entry names, and the table has the body of that declaration. -/
theorem attachedA {g m c} (h : readA g m = .ok c) : ∃ q env, ReadsA g m c q env ∧
    c.assumptions.map (·.name) = q.names ∧
    c.assumptions.map (·.at_) = (List.range q.names.length).map (⟨q.position, ·⟩) ∧
    ∀ a ∈ c.assumptions, functionNamed env "" a.name = .ok a.pred ∧
      ∃ f b, nth env.funcs a.pred = some f ∧ compileFn env f = .ok b ∧ nth c.prog.funcs a.pred = some b := by
  obtain ⟨q, env, r⟩ := readA_reads h
  obtain ⟨names, places, all⟩ := bindFrom_ok r.bound
  obtain ⟨defs, linked, _, table, prog⟩ := r.table
  refine ⟨q, env, r, names, by rw [places, List.range_eq_range'], fun a ha => ⟨all a ha, ?_⟩⟩
  have body := link_body (i := a.pred) table (by simp only [rootsA, List.mem_map]; exact ⟨a, ha, rfl⟩)
  rw [prog]
  exact body

/-- A place in the list is one assumption. Two entries of the same name are still two. -/
theorem readA_distinct {g m c} (h : readA g m = .ok c) : (c.assumptions.map (·.at_)).Nodup := by
  obtain ⟨q, _, _, _, places, _⟩ := attachedA h
  rw [places]
  exact List.pairwise_map.mpr (List.nodup_range.imp fun e k => e (Occurrence.mk.inj k).2)

theorem asks_some {es q} (h : asks es = .ok q) : es.forM stateless = .ok () ∧ q.names ≠ [] := by
  simp only [asks, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  rename_i ok
  refine ⟨ok, ?_⟩
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i names _ some
  have some : names ≠ [] := by simpa using some
  repeat' first | contradiction | (cases h; exact some) | split at h

/-- A model that is read has an assumption. So an empty list has no result. -/
theorem readA_some {g m c} (h : readA g m = .ok c) : c.assumptions ≠ [] := by
  obtain ⟨q, _, r, names, _⟩ := attachedA h
  obtain ⟨_, _, _, _, _, asked, _⟩ := r.source
  intro none
  rw [none] at names
  exact (asks_some asked).2 names.symm

/-! ## No model has states and a result here -/

/-- Every entry that `g` gives model `m` is one of `es`. -/
def Among (g : Graph) (m : String) (es : List ModelEntry) : Prop :=
  ∀ f ∈ g.files, ∀ x, Item.model x ∈ f.ast.items → x.name.text = m → ∀ e ∈ x.entries, e ∈ es

theorem Among.mono {g m es es'} (h : Among g m es) (sub : ∀ e ∈ es, e ∈ es') : Among g m es' :=
  fun f hf x hx name e he => sub e (h f hf x hx name e he)

theorem among_replace {g m es} : Among (replaceEntries g m es) m es := by
  intro f hf x hx name e he
  simp only [replaceEntries, List.mem_map] at hf
  obtain ⟨f, _, rfl⟩ := hf
  simp only [List.mem_map] at hx
  obtain ⟨i, _, same⟩ := hx
  split at same
  · rename_i y
    cases same
    split at he
    · exact he
    · rename_i other
      split at name
      · contradiction
      · simp [name] at other
  · rename_i other
    exact absurd same (other x)

theorem among_strip {g m es} (h : Among g m es) : Among (strip g m) m es := by
  intro f hf x hx name e he
  simp only [strip, List.mem_map] at hf
  obtain ⟨f, hf, rfl⟩ := hf
  simp only [List.mem_map] at hx
  obtain ⟨i, hi, same⟩ := hx
  split at same
  · rename_i y
    cases same
    split at he
    · rename_i eq
      exact h f hf y hi (by simpa using eq) e (List.mem_filter.mp he).1
    · rename_i other
      split at name
      · contradiction
      · exact h f hf y hi name e he
  · rename_i other
    exact absurd same (other x)

theorem among_view {g m es es'} (h : Among g m es) (sub : ∀ e ∈ es', e ∈ es) : Among (viewOf g m es') m es := by
  unfold viewOf
  split
  · exact among_replace.mono fun e he => sub e (List.mem_filter.mp he).1
  · exact h

theorem selected_model {m items x} (h : selectModel m items = .ok x) :
    ∀ y, Item.model y ∈ items → y.name.text = m → y = x := by
  unfold selectModel at h
  intro y hy name
  split at h
  · rename_i z one
    have mem : y ∈ [z] := by
      rw [← one]
      exact List.mem_filterMap.mpr ⟨_, hy, by simp [name]⟩
    split at h
    · cases h
      exact List.mem_singleton.mp mem
    · cases h
  · cases h

theorem entryItems_file {g path items} (h : entryItems g = .ok (path, items)) :
    ∃ f, g.files = [f] ∧ f.ast.items = items := by
  unfold entryItems at h
  split at h
  · rename_i f one
    cases h
    exact ⟨f, one, rfl⟩
  · cases h

theorem canonical_among {g m linked flat items es} (h : canonical g m = .ok (linked, flat, items, es)) :
    Among flat m es := by
  simp only [canonical, Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i unit
  split at h <;> try contradiction
  rename_i model chosen
  cases h
  obtain ⟨f, one, same⟩ := entryItems_file unit
  intro f' hf x hx name e he
  rw [one, List.mem_singleton] at hf
  subst hf
  rw [same] at hx
  exact selected_model chosen x hx name ▸ he

/-- The loader sees no entry of the model but those that the linker and the composition give. -/
theorem prepare_among {g m p fs} (h : prepare g m = .ok (p, fs)) :
    ∃ linked flat items es, canonical g m = .ok (linked, flat, items, es) ∧ Among p.view.graph m es := by
  have plan : ∀ {linked flat items es base rest}, canonical g m = .ok (linked, flat, items, es) →
      Among base m es → (∀ e ∈ rest, e ∈ es) → planOf g linked flat m items es base rest = .ok p →
      Among p.view.graph m es := by
    intro linked flat items es base rest _ all sub read
    rw [(planOf_shape read).2.2]
    exact among_view all sub
  unfold prepare at h
  split at h
  · rename_i q read
    cases h
    unfold admit at read
    split at read
    · rename_i prior
      cases read
      obtain ⟨linked, flat, items, es, found, _⟩ := prior_pends prior
      refine ⟨linked, flat, items, es, found, ?_⟩
      have all := canonical_among found
      unfold Loading.prepare at prior
      simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at prior
      split at prior <;> try contradiction
      rename_i graph modules
      split at prior <;> try contradiction
      rename_i flat' models
      split at prior <;> try contradiction
      rename_i path items' unit
      split at prior <;> try contradiction
      rename_i model chosen
      have same : canonical g m = .ok (.pinned graph, flat', items', model.entries) := by
        simp only [canonical, selectedGraph, Link.link_prior modules, Link.Linked.graph, models, unit, chosen, Bind.bind,
          Except.bind, Pure.pure, Except.pure]
      cases found.symm.trans same
      have seen : Among (Frontend.view flat m model.entries).graph m model.entries := by
        unfold Frontend.view
        dsimp only
        split
        · exact all
        · exact among_replace.mono fun e he => (List.mem_filter.mp he).1
      split at prior
      · split at prior <;> try contradiction
        rename_i view projected
        cases prior
        obtain ⟨_, _, x, unit', chosen', _, rfl⟩ := Frontend.exact_view projected
        cases unit.symm.trans unit'
        cases chosen.symm.trans chosen'
        exact seen
      · repeat' first | contradiction | (cases prior; exact seen) | split at prior
    · simp only [Bind.bind, Except.bind] at read
      split at read <;> try contradiction
      rename_i found
      exact ⟨_, _, _, _, found, plan found (canonical_among found) (fun _ h => h) read⟩
  · simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    split at h <;> try contradiction
    rename_i found
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    split at h <;> try contradiction
    rename_i read
    cases h
    exact ⟨_, _, _, _, found, plan found (among_strip (canonical_among found))
      (fun e he => (List.mem_filter.mp he).1) read⟩

theorem indexed_mem {α} : ∀ {xs : List α} {k i x}, (i, x) ∈ indexed k xs → x ∈ xs
  | [], _, _, _, h => by cases h
  | y :: ys, k, i, x, h => by
    rcases List.mem_cons.mp h with h | h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (indexed_mem h)

theorem setting_mem {es key e s} (h : setting es key = some (e, s)) :
    ∃ k, k.text = key ∧ ModelEntry.set k e s ∈ es := by
  simp only [setting, Option.map_eq_some_iff] at h
  obtain ⟨⟨j, v, t⟩, found, same⟩ := h
  cases same
  unfold settingAt at found
  obtain ⟨⟨i, x⟩, mem, eq⟩ := List.exists_of_findSome?_eq_some found
  split at eq
  · rename_i k v' s' one
    split at eq
    · rename_i name
      cases eq
      cases one
      exact ⟨k, name, indexed_mem mem⟩
    · cases eq
  · cases eq

/-- A model that the state loader takes sets `init`, after linking and composition. -/
theorem readC_init {g m d} (h : readC g m = .ok d) : ∃ linked flat items es k v s,
    canonical g m = .ok (linked, flat, items, es) ∧ k.text = "init" ∧ ModelEntry.set k v s ∈ es := by
  unfold readC at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  rename_i plan fs p
  split at h <;> try contradiction
  rename_i q is loaded
  obtain ⟨env, owner, reads, _⟩ := loadWith_reads loaded
  obtain ⟨path, all, items, model, _, v, s, _, _, unit, rfl, chosen, _, set, _⟩ := reads
  obtain ⟨linked, flat, items', es, found, among⟩ := prepare_among p
  obtain ⟨k, name, mem⟩ := setting_mem set
  obtain ⟨f, one, same⟩ := entryItems_file unit
  have inside : Item.model model ∈ f.ast.items ∧ model.name.text = m := by
    unfold selectModel at chosen
    split at chosen <;> try contradiction
    rename_i x only
    split at chosen <;> try contradiction
    cases chosen
    have : model ∈ [model] := List.mem_singleton_self _
    rw [← only] at this
    obtain ⟨i, hi, eq⟩ := List.mem_filterMap.mp this
    split at eq
    · split at eq
      · rename_i name
        cases eq
        exact ⟨same ▸ (List.mem_filter.mp hi).1, name⟩
      · cases eq
    · cases eq
  obtain ⟨original, before⟩ := StateRoot.source_setting mem
  exact ⟨linked, flat, items', es, k, original, s, found, name,
    among f (by simp [one]) model inside.1 inside.2 _ (List.mem_filter.mp before).1⟩

theorem forM_mem {α} {f : α → Except String Unit} : ∀ {xs : List α}, xs.forM f = .ok () → ∀ x ∈ xs, f x = .ok ()
  | [], _, _, h => by cases h
  | y :: ys, h, x, hx => by
    simp only [List.forM, Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    rename_i one
    rcases List.mem_cons.mp hx with rfl | hx
    · exact one
    · exact forM_mem h x hx

/-- **What is read here is refused there.** No model has a program with states and an assumption context. -/
theorem readA_stateless {g m c} (h : readA g m = .ok c) : ∀ d, readC g m ≠ .ok d := by
  intro d r
  obtain ⟨_, _, a, _⟩ := readA_reads h
  obtain ⟨_, _, _, _, found, asked, _⟩ := a
  obtain ⟨_, _, _, _, k, v, s, found', name, mem⟩ := readC_init r
  cases found.symm.trans found'
  have := forM_mem (asks_some asked).1 _ mem
  simp [stateless, name] at this

/-- So a result here excludes every verdict about states, steps and refinements, in any scope. -/
theorem assumeU_stateless {g m out} (h : AssumeU g m out) :
    (∀ scope, ¬ SafeC g m scope) ∧ (∀ scope tr f, ¬ ViolationC g m scope tr f) ∧
    (∀ scope, ¬ SafeS g m scope) ∧ (∀ scope tr f, ¬ ViolationS g m scope tr f) ∧
    (∀ route scope, ¬ SafeR g m route scope) ∧ ∀ route scope tr f, ¬ ViolationR g m route scope tr f := by
  obtain ⟨c, r, _⟩ := h
  have none := readA_stateless r
  exact ⟨fun _ ⟨d, b, _⟩ => none d b.1, fun _ _ _ ⟨d, b, _⟩ => none d b.1,
    fun _ ⟨_, b, _⟩ => none _ (boundC_of_boundS b).1, fun _ _ _ ⟨_, b, _⟩ => none _ (boundC_of_boundS b).1,
    fun _ _ ⟨_, b, _⟩ => none _ (boundC_of_boundS (boundS_of_boundR b)).1,
    fun _ _ _ _ ⟨_, b, _⟩ => none _ (boundC_of_boundS (boundS_of_boundR b)).1⟩

theorem assumeA_stateless {g m out} (h : AssumeA g m out) :
    (∀ scope, ¬ SafeC g m scope) ∧ (∀ scope tr f, ¬ ViolationC g m scope tr f) ∧
    (∀ scope, ¬ SafeS g m scope) ∧ (∀ scope tr f, ¬ ViolationS g m scope tr f) ∧
    (∀ route scope, ¬ SafeR g m route scope) ∧ ∀ route scope tr f, ¬ ViolationR g m route scope tr f :=
  assumeU_stateless h.meant

end F0.V11
