import V11Refine

/-!
# Rankings for a leads-to property

`rankings = [ranking(State::live, [(State::rank, State::helper)])]` says why `leads_to(from, to)` holds under
the model's fairness (F0017 §7, `lower/ranking.rs`). The state semantics leaves out `fairness`,
`properties` and `rankings`, and that does not change: one ranking is judged here, beside what `readC`
gives.

A behavior starts in an admitted start. Each of its steps is one that the constraints let through, or changes
nothing. So everything here is about the constrained system, as in Rust:

- the property waits in a state where `from` holds and `to` does not;
- the helper is the one action that the model's fairness lists, weakly fair. It is enabled in a state if one of
  its steps changes the state and the constraints let it through;
- where the property waits, the rank is a natural number and the helper is enabled (VC 0 and 1), no step to a
  state that waits raises the rank, and one of the helper lowers it (VC 3);
- a step from a state where `from` holds ends in one where `from` or `to` holds. Rust calls this `Vc::Stay`;
- each step of the helper is one of `next` (VC 5), and where the constraints stop all of the helper's steps
  there was none (VC 6).

From this follow the property itself (`Ranked.Owes.leads`), that every finite behavior goes on as a fair one
(`Ranked.Owes.closed`), and that fairness means the same whether enabledness looks at the constraints or, as
in the engine, does not (`Ranked.Owes.agrees`).

One shape is read: a `leads_to` of two predicates of the state, one weakly fair action as all of the fairness,
and one case without a guard and with one level. Every other source is refused or left open, never read as
something else. A ranking for the fairness of a spec that the model refines says nothing about the model's own
property, so it stays open too.

This file is a part of the statement. What checks a certificate is in `v11_rank/`, and nothing here may
import it.
-/

namespace F0.V11
open Surface SourceSem Frontend Loading
open F0.Canonical (Coverage)

/-! ## The settings of the source -/

/-- The value and the position of a setting that the state semantics leaves out. -/
def leftOutK (p : Plan) (key : String) : Except String (Option (Expr × Nat)) :=
  match p.view.metadata.excluded.filter (sets [key] ·.1) with
  | [] => .ok none
  | [(.set _ e _, i)] => .ok (some (e, i))
  | _ => throw (key ++ " setting")

/-- The method that a path names, if it is one of the state type. -/
def own (owner : String) (e : Expr) : Option String :=
  match SourceSem.pair e with
  | some (o, f) => if o.text == owner then some f.text else none
  | none => none

/-- One entry of `rankings`. -/
structure RankEntry where
  /-- What it ranks, as the linker resolved it. -/
  target : List String
  /-- The rank and the helper, if there is one case, without a guard, with one level that names both. -/
  level : Option (String × String)
  deriving DecidableEq

def rankEntry (owner : String) : Expr → Except String RankEntry
  | .mk (.call (.mk (.path ⟨[r], _⟩) _) (.mk none (.mk (.path t) _) :: cases)) _ => do
    unless r.text == "ranking" && !cases.isEmpty do throw "ranking"
    let level := match cases with
      | [.mk none (.mk (.seq [.mk (.tuple [rank, helper]) _]) _)] =>
        match own owner rank, own owner helper with
        | some r, some h => some (r, h)
        | _, _ => none
      | _ => none
    return ⟨t.segments.map (·.text), level⟩
  | _ => throw "ranking"

/-- The action of `[weakly_fair(State::action)]`. A second condition is refused, since machine closure is about
all of them, and so are a strong one and one with binders. -/
def fairAction (owner : String) (value : Expr) : Except String String :=
  match listOf value with
  | [.mk (.call (.mk (.path ⟨[w], _⟩) _) [.mk none a]) _] => do
    unless w.text == "weakly_fair" do throw "fairness"
    let some h := own owner a | throw "fairness"
    return h
  | _ => throw "fairness"

/-- The three settings with their positions in the model. -/
structure Rankings where
  fairness : Nat
  helper : String
  properties : Nat
  /-- Every listed property, by its method. -/
  listed : List String
  position : Nat
  entries : List RankEntry
  deriving DecidableEq

/-- The items of the model, and its state type. -/
def ownerOf (p : Plan) (m : String) : Except String (List Item × String) := do
  let .ok (_, items) := entryItems p.canonical | throw "unit"
  let .ok model := selectModel m items | throw "selection"
  return (items, ← endpoints items model.entries)

def rankingsOf (p : Plan) (m : String) : Except String Rankings := do
  let (_, owner) ← ownerOf p m
  let some (f, i) ← leftOutK p "fairness" | throw "no fairness"
  let some (ps, j) ← leftOutK p "properties" | throw "no properties"
  let some (rs, k) ← leftOutK p "rankings" | throw "no rankings"
  let helper ← fairAction owner f
  let listed ← (listOf ps).mapM fun e => match own owner e with
    | some x => pure x
    | none => throw "property path"
  return ⟨i, helper, j, listed, k, ← (listOf rs).mapM (rankEntry owner)⟩

/-- What one ranking is about, by the names of its methods. -/
structure RankSource where
  /-- Its place in `rankings`, from 0. -/
  index : Nat
  property : String
  from_ : String
  to_ : String
  rank : String
  helper : String
  deriving DecidableEq

/-- The two predicates of `fn property() -> Temporal { leads_to(State::from, State::to) }`. -/
def leadsTo (items : List Item) (owner name : String) : Except String (String × String) := do
  let f ← methodAt items owner name
  unless f.kind == .fn && f.selfParam.isNone && typeName? f.ret == some "Temporal" do
    throw "property signature"
  let .mk [] (.mk (.call (.mk (.path ⟨[l], _⟩) _) [.mk none p, .mk none q]) _) _ := f.body
    | throw "property body"
  unless l.text == "leads_to" do throw "property body"
  match own owner p, own owner q with
  | some p, some q => return (p, q)
  | _, _ => throw "property predicate"

/-- Ranking `k` of the list. Its target must be one property of the model that is listed once, and no other
ranking may have the same target. Its helper must be the fair action. -/
def rankSource (p : Plan) (m : String) (rs : Rankings) (k : Nat) : Except String RankSource := do
  let (items, owner) ← ownerOf p m
  let some e := rs.entries[k]? | throw "no such ranking"
  let [o, property] := e.target | throw "target"
  unless o == owner && rs.listed.count property == 1 && (rs.entries.map (·.target)).count e.target == 1 do
    throw "target"
  let some (rank, helper) := e.level | throw "levels"
  unless helper == rs.helper do throw "helper"
  let (from_, to_) ← leadsTo items owner property
  return { index := k, property, from_, to_, rank, helper }

/-! ## What the names run -/

/-- One ranking, ready to be evaluated. -/
structure Ranked where
  source : RankSource
  /-- A table with the two predicates and the rank, compiled against the declarations of the model. -/
  table : Prog
  from_ : Nat
  to_ : Nat
  rank : Nat
  /-- The helper, by its place among the actions. It runs on the model's own table, as `next` does. -/
  helper : Nat

/-- A rank is `fn(self) -> Int`, also of a type with fewer numbers. -/
def rankNamed (env : Env) (owner name : String) : M Nat :=
  match callable env.funcs owner name with
  | some (i, f) => do
    unless f.params.isEmpty && f.selfParam.any (·.mode == .move) do throw (.frame "rank signature")
    match ← result env owner f with
    | .int | .nat | .range .. => pure i
    | _ => throw (.frame "rank signature")
  | none => throw (.name name)

/-- A helper is `action(self) -> State`. -/
def helperNamed (env : Env) (owner name : String) : M Nat :=
  match callable env.acts owner name with
  | some (i, f) => do
    let some d := declAt env owner | throw (.name owner)
    unless f.params.isEmpty && f.selfParam.any (·.mode == .move) &&
        sameTy depth (← result env owner f) (.data d) do throw (.frame "helper signature")
    pure i
  | none => throw (.name name)

def compiled (env : Env) (defs : Defs) (owner : String) (s : RankSource) : M Ranked := do
  let p ← functionNamed env owner s.from_
  let q ← functionNamed env owner s.to_
  let r ← rankNamed env owner s.rank
  let h ← helperNamed env owner s.helper
  let linked ← link env [(false, p), (false, q), (false, r)]
  return ⟨s, { linked with defs }, p, q, r, h⟩

/-- Ranking `k` of model `m`. The states are not looked at. -/
def rankedOf (g : Graph) (m : String) (k : Nat) : Except Refusal (Rankings × Ranked) :=
  match prepare g m with
  | .error e => .error (.admission e)
  | .ok (plan, _) => match rankingsOf plan m with
    | .error e => .error (.admission e)
    | .ok rs => match rankSource plan m rs k with
      | .error e => .error (.admission e)
      | .ok s => match scene plan m with
        | .gap w => .error (.gap w)
        | .stop w => .error (.stop w)
        | .ok (env, defs, owner) => match compiled env defs owner s with
          | .error w => .error (.gap w)
          | .ok r => .ok (rs, r)

/-- What a state is asked. Only a Boolean is an answer. -/
def Ranked.says (r : Ranked) (f : Nat) (v : V) : Res Bool :=
  match eval r.table budget [] (.call f [.lit v]) with
  | .ok (.bool b) => .ok b
  | .ok _ => .gap (.frame "predicate value")
  | .fault => .fault
  | .gap g => .gap g

def Ranked.rankAt (r : Ranked) (v : V) : Res Int :=
  match eval r.table budget [] (.call r.rank [.lit v]) with
  | .ok (.int z) => .ok z
  | .ok _ => .gap (.frame "rank value")
  | .fault => .fault
  | .gap g => .gap g

/-- The property waits here: `from` holds and `to` does not. -/
def Ranked.Waits (r : Ranked) (v : V) : Prop :=
  r.says r.from_ v = .ok true ∧ r.says r.to_ v = .ok false

/-- Every state that the helper steps to. A fault in any branch is a fault. -/
def Ranked.after (r : Ranked) (c : Context) (v : V) : Res (List V) :=
  (run c.base.prog budget [] (.call r.helper [.lit v])).whole

/-- A step of the helper that changes the state. The constraints are not asked. -/
def Ranked.Moves (r : Ranked) (c : Context) (v w : V) : Prop :=
  v ≠ w ∧ ∃ ws, r.after c v = .ok ws ∧ w ∈ ws

/-- One that the constraints let through. -/
def Ranked.Helps (r : Ranked) (c : Context) (v w : V) : Prop :=
  r.Moves c v w ∧ c.lets (some v) w = .ok true

def Ranked.Enabled (r : Ranked) (c : Context) (v : V) : Prop := ∃ w, r.Helps c v w

/-- As the engine has it, which does not look at the constraints. -/
def Ranked.EnabledRaw (r : Ranked) (c : Context) (v : V) : Prop := ∃ w, r.Moves c v w

/-! ## Behaviors -/

/-- A step that the constraints let through. -/
def Context.Goes (c : Context) (v w : V) : Prop :=
  w ∈ c.base.edges v ∧ c.lets (some v) w = .ok true

/-- An infinite run of the constrained system. It may stand still for ever, as in TLA. -/
structure Context.Behavior (c : Context) (σ : Nat → V) : Prop where
  start : σ 0 ∈ c.base.starts
  admitted : c.lets none (σ 0) = .ok true
  step : ∀ n, σ (n + 1) = σ n ∨ c.Goes (σ n) (σ (n + 1))

/-- Weak fairness of the helper: again and again it is not enabled or it takes a step. -/
def Ranked.Fair (r : Ranked) (c : Context) (σ : Nat → V) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (¬ r.Enabled c (σ m) ∨ r.Helps c (σ m) (σ (m + 1)))

/-- The same with the engine's enabledness. -/
def Ranked.FairRaw (r : Ranked) (c : Context) (σ : Nat → V) : Prop :=
  ∀ n, ∃ m, n ≤ m ∧ (¬ r.EnabledRaw c (σ m) ∨ r.Helps c (σ m) (σ (m + 1)))

/-- `leads_to(from, to)` under the fairness of the model. -/
def Ranked.LeadsTo (r : Ranked) (c : Context) : Prop :=
  ∀ σ, c.Behavior σ → r.Fair c σ → ∀ n, r.says r.from_ (σ n) = .ok true →
    ∃ m, n ≤ m ∧ r.says r.to_ (σ m) = .ok true

/-- Fairness forbids no finite run: however a behavior begins, it can go on as a fair one. -/
def Ranked.Closed (r : Ranked) (c : Context) : Prop :=
  ∀ σ, c.Behavior σ → ∀ n, ∃ τ, c.Behavior τ ∧ r.Fair c τ ∧ ∀ i, i ≤ n → τ i = σ i

/-- Both readings of enabledness call the same behaviors fair. -/
def Ranked.Agrees (r : Ranked) (c : Context) : Prop :=
  ∀ σ, c.Behavior σ → (r.Fair c σ ↔ r.FairRaw c σ)

/-! ## What a ranking owes -/

/-- The obligations, each of every state within the constraints. -/
structure Ranked.Owes (r : Ranked) (c : Context) : Prop where
  /-- Both predicates have an answer. -/
  answers : ∀ v, c.Within v → ∃ p q, r.says r.from_ v = .ok p ∧ r.says r.to_ v = .ok q
  /-- The helper runs through. If it could fault, a state where it does would count as one where it is not
  enabled. -/
  runs : ∀ v, c.Within v → ∃ ws, r.after c v = .ok ws
  /-- `Vc::Natural` -/
  natural : ∀ v, c.Within v → r.Waits v → ∃ z, r.rankAt v = .ok z ∧ 0 ≤ z
  /-- `Vc::Node` -/
  node : ∀ v, c.Within v → r.Waits v → r.Enabled c v
  /-- `Vc::Edge` -/
  edge : ∀ v w, c.Within v → c.Goes v w → r.Waits v → r.Waits w →
    ∃ x y, r.rankAt v = .ok x ∧ r.rankAt w = .ok y ∧ y ≤ x ∧ (r.Helps c v w → y < x)
  /-- `Vc::Stay` -/
  stay : ∀ v w, c.Within v → c.Goes v w → r.says r.from_ v = .ok true →
    r.says r.from_ w = .ok true ∨ r.says r.to_ w = .ok true
  /-- `Closure::sub_action` -/
  sub : ∀ v w, c.Within v → r.Moves c v w → w ∈ c.base.edges v
  /-- `Closure::agree` -/
  agree : ∀ v, c.Within v → r.EnabledRaw c v → r.Enabled c v

/-- What a proved ranking says of the model. -/
structure Ranked.Holds (r : Ranked) (c : Context) : Prop where
  owes : r.Owes c
  leads : r.LeadsTo c
  closed : r.Closed c
  agrees : r.Agrees c

/-- The model is safe within its constraints and the stated scope, and ranking `k` proves its property. -/
def LiveK (g : Graph) (m : String) (k : Nat) (scope : Coverage) : Prop :=
  ∃ c rs r, BoundC g m scope c ∧ rankedOf g m k = .ok (rs, r) ∧ c.Safe ∧ r.Holds c

/-! ## The obligations are enough -/

theorem Context.Behavior.within {c : Context} {σ} (b : c.Behavior σ) : ∀ n, c.Within (σ n)
  | 0 => .start b.start b.admitted
  | n + 1 => by
    rcases b.step n with same | ⟨raw, ok⟩
    · rw [same]; exact b.within n
    · exact .step (b.within n) raw ok

section
variable {r : Ranked} {c : Context}

/-- Where `from` holds, `to` does or the property waits. -/
theorem Ranked.Owes.waits (h : r.Owes c) {v} (inside : c.Within v) (p : r.says r.from_ v = .ok true) :
    r.Waits v ∨ r.says r.to_ v = .ok true := by
  obtain ⟨_, q, _, e⟩ := h.answers v inside
  cases q with
  | true => exact .inr e
  | false => exact .inl ⟨p, e⟩

/-- One step of a behavior from a state that waits: the goal, or a state that waits with no greater rank. A
step of the helper lowers it. -/
theorem Ranked.Owes.next (h : r.Owes c) {σ} (b : c.Behavior σ) {n x} (w : r.Waits (σ n))
    (at_ : r.rankAt (σ n) = .ok x) : r.says r.to_ (σ (n + 1)) = .ok true ∨
      (r.Waits (σ (n + 1)) ∧ ∃ y, r.rankAt (σ (n + 1)) = .ok y ∧ y ≤ x ∧
        (r.Helps c (σ n) (σ (n + 1)) → y < x)) := by
  rcases b.step n with same | goes
  · rw [same]
    exact .inr ⟨w, x, at_, Int.le_refl _, fun k => absurd rfl k.1.1⟩
  · have inside := b.within n
    have there := b.within (n + 1)
    have go : r.says r.from_ (σ (n + 1)) = .ok true → _ := fun p => (h.waits there p).symm
    rcases h.stay _ _ inside goes w.1 with p | q
    · rcases go p with q | w'
      · exact .inl q
      · obtain ⟨x', y, e, e', le, lt⟩ := h.edge _ _ inside goes w w'
        cases at_.symm.trans e
        exact .inr ⟨w', y, e', le, lt⟩
    · exact .inl q

/-- The rank of a state that waits bounds the steps that the helper takes before the goal. -/
theorem Ranked.Owes.descends (h : r.Owes c) {σ} (b : c.Behavior σ) (f : r.Fair c σ) :
    ∀ (k : Nat) n x, r.Waits (σ n) → r.rankAt (σ n) = .ok x → x < k →
      ∃ m, n ≤ m ∧ r.says r.to_ (σ m) = .ok true
  | 0, n, x, w, e, lt => by
    obtain ⟨y, e', pos⟩ := h.natural _ (b.within n) w
    cases e.symm.trans e'
    omega
  | k + 1, n, x, w, e, lt => by
    have walk : ∀ i, (∃ m, n ≤ m ∧ r.says r.to_ (σ m) = .ok true) ∨
        (r.Waits (σ (n + i)) ∧ ∃ y, r.rankAt (σ (n + i)) = .ok y ∧ y ≤ x) := by
      intro i
      induction i with
      | zero => exact .inr ⟨w, x, e, Int.le_refl _⟩
      | succ i ih =>
        rcases ih with done | ⟨w', y, e', le⟩
        · exact .inl done
        · rcases h.next b w' e' with q | ⟨w'', z, e'', le', _⟩
          · exact .inl ⟨n + i + 1, by omega, q⟩
          · exact .inr ⟨w'', z, e'', Int.le_trans le' le⟩
    obtain ⟨m, later, fair⟩ := f n
    rcases walk (m - n) with done | ⟨w', y, e', le⟩
    · exact done
    · rw [show n + (m - n) = m by omega] at w' e'
      rcases fair with off | helps
      · exact absurd (h.node _ (b.within m) w') off
      · rcases h.next b w' e' with q | ⟨w'', z, e'', _, down⟩
        · exact ⟨m + 1, by omega, q⟩
        · obtain ⟨j, l, q⟩ := h.descends b f k (m + 1) z w'' e'' (by have := down helps; omega)
          exact ⟨j, by omega, q⟩

/-- **The property holds** of every fair behavior. -/
theorem Ranked.Owes.leads (h : r.Owes c) : r.LeadsTo c := by
  intro σ b f n p
  rcases h.waits (b.within n) p with w | q
  · obtain ⟨x, e, pos⟩ := h.natural _ (b.within n) w
    exact h.descends b f (x.toNat + 1) n x w e (by omega)
  · exact ⟨n, Nat.le_refl _, q⟩

/-- A step of the helper is one of the constrained system. -/
theorem Ranked.Owes.goes (h : r.Owes c) {v w} (inside : c.Within v) (k : r.Helps c v w) : c.Goes v w :=
  ⟨h.sub v w inside k.1, k.2⟩

open Classical in
/-- A step of the helper where there is one. -/
noncomputable def Ranked.push (r : Ranked) (c : Context) (v : V) : V :=
  if h : r.Enabled c v then Classical.choose h else v

/-- `σ` up to `n`, and then nothing but the helper. -/
noncomputable def Ranked.pushed (r : Ranked) (c : Context) (σ : Nat → V) (n : Nat) : Nat → V
  | 0 => σ 0
  | i + 1 => if i + 1 ≤ n then σ (i + 1) else r.push c (Ranked.pushed r c σ n i)

theorem Ranked.pushed_early {σ : Nat → V} {n} : ∀ {i}, i ≤ n → r.pushed c σ n i = σ i
  | 0, _ => rfl
  | i + 1, le => by simp only [Ranked.pushed, le, ite_true]

theorem Ranked.pushed_late {σ : Nat → V} {n i} (le : n ≤ i) :
    r.pushed c σ n (i + 1) = r.push c (r.pushed c σ n i) := by
  simp only [Ranked.pushed, show ¬ i + 1 ≤ n by omega, ite_false]

theorem Ranked.push_spec (v : V) :
    (¬ r.Enabled c v ∧ r.push c v = v) ∨ r.Helps c v (r.push c v) := by
  unfold Ranked.push
  split
  · rename_i e; exact .inr (Classical.choose_spec e)
  · rename_i no; exact .inl ⟨no, rfl⟩

/-- **Machine closure.** -/
theorem Ranked.Owes.closed (h : r.Owes c) : r.Closed c := by
  intro σ b n
  have start : r.pushed c σ n 0 = σ 0 := rfl
  have move : ∀ i, c.Within (r.pushed c σ n i) → (r.pushed c σ n (i + 1) = r.pushed c σ n i ∨
      c.Goes (r.pushed c σ n i) (r.pushed c σ n (i + 1))) := by
    intro i inside
    by_cases le : i + 1 ≤ n
    · rw [Ranked.pushed_early le, Ranked.pushed_early (Nat.le_of_succ_le le)]
      exact b.step i
    · rw [Ranked.pushed_late (by omega)]
      rcases Ranked.push_spec (r := r) (c := c) (r.pushed c σ n i) with ⟨_, same⟩ | helps
      · exact .inl same
      · exact .inr (h.goes inside helps)
  have inside : ∀ i, c.Within (r.pushed c σ n i) := by
    intro i
    induction i with
    | zero => exact b.within 0
    | succ i ih =>
      rcases move i ih with same | ⟨raw, ok⟩
      · rw [same]; exact ih
      · exact .step ih raw ok
  refine ⟨r.pushed c σ n, ⟨start ▸ b.start, start ▸ b.admitted, fun i => move i (inside i)⟩, fun i => ?_,
    fun i => Ranked.pushed_early⟩
  refine ⟨max i n, Nat.le_max_left .., ?_⟩
  rw [Ranked.pushed_late (Nat.le_max_right ..)]
  rcases Ranked.push_spec (r := r) (c := c) (r.pushed c σ n (max i n)) with ⟨off, _⟩ | helps
  · exact .inl off
  · exact .inr helps

/-- **The constraints make no difference to fairness.** -/
theorem Ranked.Owes.agrees (h : r.Owes c) : r.Agrees c := by
  intro σ b
  have same : ∀ n, r.Enabled c (σ n) ↔ r.EnabledRaw c (σ n) := fun n =>
    ⟨fun ⟨w, k⟩ => ⟨w, k.1⟩, h.agree _ (b.within n)⟩
  simp only [Ranked.Fair, Ranked.FairRaw, same]

theorem Ranked.Owes.holds (h : r.Owes c) : r.Holds c := ⟨h, h.leads, h.closed, h.agrees⟩
end

/-! ## Something is proved -/

/-- A safe model has a behavior that is fair, so its property is about something. -/
theorem Ranked.Holds.inhabited {g m scope c} {r : Ranked} (bound : BoundC g m scope c) (safe : c.Safe)
    (h : r.Holds c) : ∃ σ, c.Behavior σ ∧ r.Fair c σ := by
  obtain ⟨v, raw, ok⟩ : ∃ v ∈ c.base.starts, c.lets none v = .ok true := by
    by_cases k : c.constraints = []
    · obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ (readC_starts bound.1)
      exact ⟨v, hv, by simp [Context.lets_none, Context.filters, k, Program.admits, Program.meets]⟩
    · exact ((Context.filtered k).mp safe).1
  obtain ⟨τ, b, f, _⟩ := h.closed (fun _ => v) ⟨raw, ok, fun _ => .inl rfl⟩ 0
  exact ⟨τ, b, f⟩

theorem safeC_of_liveK {g m k scope} : LiveK g m k scope → SafeC g m scope
  | ⟨c, _, _, b, _, safe, _⟩ => ⟨c, b, safe⟩

/-- A proof of `SafeC` is the first half of `LiveK`, as it stands. -/
theorem liveK_of_safeC {g m k scope c rs r} (bound : BoundC g m scope c) (read : rankedOf g m k = .ok (rs, r))
    (states : SafeC g m scope) (owes : r.Owes c) : LiveK g m k scope :=
  ⟨c, rs, r, bound, read, (safeC_iff bound).mp states, owes.holds⟩

/-- What is proved is of the one model and the one ranking that the source gives. -/
theorem liveK_iff {g m k scope c rs r} (bound : BoundC g m scope c) (read : rankedOf g m k = .ok (rs, r)) :
    LiveK g m k scope ↔ c.Safe ∧ r.Holds c := by
  constructor
  · rintro ⟨d, _, s, b, e, safe, holds⟩
    cases Except.ok.inj (b.1.symm.trans bound.1)
    cases Except.ok.inj (e.symm.trans read)
    exact ⟨safe, holds⟩
  · exact fun ⟨safe, holds⟩ => ⟨c, rs, r, bound, read, safe, holds⟩

/-! ## The ranking runs what the source names -/

/-- The four functions that `s` names, as declared in `env`, and the table of the first three. -/
structure Ranked.Runs (r : Ranked) (env : Env) (owner : String) : Prop where
  from_ : functionNamed env owner r.source.from_ = .ok r.from_
  to_ : functionNamed env owner r.source.to_ = .ok r.to_
  rank : rankNamed env owner r.source.rank = .ok r.rank
  helper : helperNamed env owner r.source.helper = .ok r.helper
  table : ∃ defs linked, defsOf env = .ok defs ∧
    link env [(false, r.from_), (false, r.to_), (false, r.rank)] = .ok linked ∧ r.table = { linked with defs }

theorem compiled_runs {env defs owner s r} (types : defsOf env = .ok defs)
    (h : compiled env defs owner s = .ok r) : r.source = s ∧ r.Runs env owner := by
  unfold compiled at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; exact ⟨rfl, by assumption, by assumption, by assumption, by assumption, _, _, types, by assumption, rfl⟩)
    | split at h

/-- The model's own actions are compiled from the same environment as the ranking. -/
theorem loadWith_acts {plan m extra p is} (h : loadWith plan m extra = .ok (p, is)) :
    ∃ env owner roots linked, Reads plan m env owner ∧ link env roots = .ok linked ∧ p.prog.acts = linked.acts := by
  obtain ⟨env, owner, reads, _⟩ := loadWith_reads h
  have read := reads
  obtain ⟨path, all, _, model, consts, e, s, o, n, unit, rfl, chosen, scope, set, path', same⟩ := reads
  unfold loadWith at h
  obtain ⟨⟨path, all⟩, unit', h⟩ := Load.bind_ok h
  cases (ofRes_ok unit').symm.trans unit
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨model, chosen', h⟩ := Load.bind_ok h
  cases (ofRes_ok chosen').symm.trans chosen
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨⟨consts, env⟩, scope', h⟩ := Load.bind_ok h
  cases scope'.symm.trans scope
  obtain ⟨defs, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  obtain ⟨linked, table, h⟩ := Load.bind_ok h
  obtain ⟨_, _, h⟩ := Load.bind_ok h
  split at h <;> try contradiction
  cases h
  exact ⟨env, owner, _, linked, read, linkModel_link (Load.of_ok table), rfl⟩

/-- **Each part of the ranking is what the source names**, read in the environment of the model, and the helper
runs on the table on which `next` runs. -/
theorem attachedK {g m k plan fs c rs r} (p : prepare g m = .ok (plan, fs)) (b : readC g m = .ok c)
    (h : rankedOf g m k = .ok (rs, r)) : rankingsOf plan m = .ok rs ∧
      rankSource plan m rs k = .ok r.source ∧ ∃ env owner, Reads plan m env owner ∧ r.Runs env owner ∧
        ∃ roots linked, link env roots = .ok linked ∧ c.base.prog.acts = linked.acts := by
  unfold rankedOf at h
  rw [p] at h
  dsimp only at h
  split at h <;> try contradiction
  rename_i rs' settings
  split at h <;> try contradiction
  rename_i s source
  split at h <;> try contradiction
  rename_i env defs owner sc
  obtain ⟨reads, types⟩ := scene_reads sc
  split at h <;> try contradiction
  rename_i r' run
  cases h
  obtain ⟨same, runs⟩ := compiled_runs types run
  refine ⟨settings, same ▸ source, env, owner, reads, runs, ?_⟩
  unfold readC at b
  dsimp only at b
  split at b <;> try contradiction
  rw [p] at b
  dsimp only at b
  split at b <;> try contradiction
  rename_i loaded
  split at b <;> try contradiction
  cases b
  obtain ⟨env', owner', roots, linked, reads', table, acts⟩ := loadWith_acts loaded
  obtain ⟨rfl, _⟩ := reads.unique reads'
  exact ⟨roots, linked, table, acts⟩

end F0.V11
