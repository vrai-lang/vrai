import SourceStatement
import V11Constrain

/-!
# The v1.1 source statement

Unsigned. This is the only statement of the v1.1 semantics. A claim names a decoded graph, a model,
everything the model sets that the claim does not cover, the constraints it is subject to, the
refinement requests it leaves open, and an outcome. All of them are functions of the source, so a
claim cannot drop or change one. `Setting`, `Scope` and `omitted` are those of the v1.0 draft.

Parsing and type checking of the source text are not part of a claim.
-/

namespace SourceStatementV11
open Surface F0.V11
open F0.Loading (Plan Pending)
open SourceDraft (Setting Scope omitted)

inductive Outcome where
  | safe
  /-- The last state of the trace comes first. -/
  | violation (trace : List V) (failure : SourceSem.Failure)

/-- The constraints in force, in source order. One setting can list several. -/
def slots (fs : List Filter) : List Setting := fs.map fun f => ("constraints", f.position)

/-- How a claim must describe the model that the source gives. A `Full` claim omits nothing. The
constraints then are the only entries that the semantics does not see as entries. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) (plan : Plan) (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  omissions : scope.omitted = omitted plan
  requests : pending = plan.pending
  slots : constraints = slots filters
  full : scope = .Full → coverageOf plan = .full ∧ pending = [] ∧
    plan.view.graph = if filters.isEmpty then plan.canonical else strip plan.canonical m

/-- `readC` gives a program only if the assumptions hold and there is an initial state, so an outcome
implies both. -/
def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => SafeC g m scope
  | .violation tr f => ViolationC g m scope tr f

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (pending : List Pending) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints pending plan filters ∧
    Verdict g m (coverageOf plan) out

/-- The same outcome for a model without constraints. -/
def Plain (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => Safe g m scope
  | .violation tr f => Violation g m scope tr f

/-! ## The constraints of a claim are those of the program -/

theorem attach_slots : ∀ {fs is ks}, attach fs is = some ks → ks.map (·.setting) = slots fs
  | [], [], _, h => by cases h; rfl
  | [], _ :: _, _, h => by cases h
  | _ :: _, [], _, h => by cases h
  | f :: fs, i :: is, ks, h => by
    simp only [attach, Option.map_eq_some_iff] at h
    obtain ⟨rest, e, rfl⟩ := h
    simp only [List.map_cons, attach_slots e, slots]

theorem filters_eq {g m plan fs c} (p : prepare g m = .ok (plan, fs)) (r : readC g m = .ok c) :
    c.filters.map (·.setting) = slots fs := by
  unfold readC at r
  dsimp only at r
  split at r <;> try contradiction
  rw [p] at r
  dsimp only at r
  split at r <;> try contradiction
  split at r <;> try contradiction
  rename_i ks e
  cases r
  exact attach_slots e

theorem Claim.filters {g m scope constraints pending out}
    (h : Claim g m scope constraints pending out) :
    ∃ c, readC g m = .ok c ∧ constraints = c.filters.map (·.setting) := by
  obtain ⟨plan, fs, d, v⟩ := h
  cases out with
  | safe =>
    obtain ⟨c, b, _⟩ := v
    exact ⟨c, b.1, d.slots.trans (filters_eq d.prepared b.1).symm⟩
  | violation =>
    obtain ⟨c, b, _⟩ := v
    exact ⟨c, b.1, d.slots.trans (filters_eq d.prepared b.1).symm⟩

/-- Without constraints a claim is about plain safety, or a plain counterexample. -/
theorem claim_plain {g m scope pending out} : Claim g m scope [] pending out ↔
    ∃ plan, Describes g m scope [] pending plan [] ∧ Plain g m (coverageOf plan) out := by
  constructor
  · rintro ⟨plan, fs, d, v⟩
    have none : fs = [] := List.map_eq_nil_iff.mp d.slots.symm
    subst none
    refine ⟨plan, d, ?_⟩
    have empty : ∀ {c}, readC g m = .ok c → c.filters = [] := fun r =>
      List.map_eq_nil_iff.mp (filters_eq d.prepared r)
    cases out with
    | safe =>
      obtain ⟨c, b, s⟩ := v
      exact safe_plain.mp ⟨c, b, empty b.1, s⟩
    | violation tr f =>
      obtain ⟨c, b, s⟩ := v
      exact violation_plain.mp ⟨c, b, empty b.1, s⟩
  · rintro ⟨plan, d, v⟩
    refine ⟨plan, [], d, ?_⟩
    cases out with
    | safe => exact safeC_of_safe v
    | violation => exact violationC_of_violation v

/-- Scope, constraints and open requests are functions of the source. No claim can choose them. -/
theorem claim_constraints {g m scope scope' ks ks' pending pending' out out'}
    (a : Claim g m scope ks pending out) (b : Claim g m scope' ks' pending' out') :
    scope = scope' ∧ ks = ks' ∧ pending = pending' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  refine ⟨?_, d.slots.trans e.slots.symm, d.requests.trans e.requests.symm⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- A model never has both outcomes, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' pending pending' tr f}
    (a : Claim g m scope ks pending .safe) : ¬ Claim g m scope' ks' pending' (.violation tr f) := by
  rintro ⟨_, _, _, v⟩
  obtain ⟨_, _, _, s⟩ := a
  exact exclusiveC s v

/-- A claim that omits nothing gives the whole result for the model within its constraints. -/
theorem recover_full {g m scope ks pending out} (h : Claim g m scope ks pending out)
    (empty : scope.omitted = []) : pending = [] ∧ Verdict g m .full out := by
  obtain ⟨plan, fs, d, v⟩ := h
  obtain ⟨coverage, none, _⟩ := d.full ((SourceDraft.full_iff _).mp empty)
  exact ⟨none, coverage ▸ v⟩

/-! ## Claims from proofs -/

theorem view_full {g : Graph} {m es} (h : (Frontend.partition es).excluded = []) :
    (Frontend.view g m es).graph = g := by
  simp [Frontend.view, h]

theorem prepare_view {g m plan} (h : F0.Loading.prepare g m = .ok plan)
    (none : plan.view.metadata.excluded = []) : plan.view.graph = plan.canonical := by
  unfold F0.Loading.prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; exact view_full none)
    | (cases h
       rename_i e
       obtain ⟨_, _, _, _, _, _, k⟩ := Frontend.exact_view e
       dsimp only at none ⊢
       rw [k] at none ⊢
       exact view_full none)
    | split at h

theorem admit_view {g m plan} (h : admit g m = .ok plan)
    (none : plan.view.metadata.excluded = []) : plan.view.graph = plan.canonical := by
  unfold admit at h
  split at h
  · rename_i e
    cases h
    exact prepare_view e none
  · simp only [Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    obtain ⟨_, flat, view⟩ := planOf_shape h
    rw [view] at none ⊢
    rw [flat]
    exact viewOf_whole (parts_omits none)

theorem plan_view {g m plan fs} (h : prepare g m = .ok (plan, fs))
    (none : plan.view.metadata.excluded = []) :
    plan.view.graph = if fs.isEmpty then plan.canonical else strip plan.canonical m := by
  rcases prepare_cases h with ⟨read, rfl⟩ | ⟨some, _, es, view⟩
  · exact admit_view read none
  · rw [view] at none ⊢
    have whole := parts_omits none
    have rest : (es.filter (!isFilter ·)).any omits = false := by
      simp only [List.any_eq_false, List.mem_filter] at whole ⊢
      exact fun e he => whole e he.1
    cases fs with
    | nil => exact absurd rfl some
    | cons => exact viewOf_whole rest

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (coverage : F0.Canonical.Coverage) : Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (plan, fs) => decide (scope.omitted = omitted plan) && decide (constraints = slots fs) &&
      decide (coverageOf plan = coverage) &&
      (!scope.omitted.isEmpty || plan.view.metadata.excluded.isEmpty && plan.pending.isEmpty)

def pendingOf (g : Graph) (m : String) : List Pending :=
  match prepare g m with | .ok (plan, _) => plan.pending | .error _ => []

theorem claim {g m scope constraints coverage out}
    (d : describes g m scope constraints coverage = true) (v : Verdict g m coverage out) :
    Claim g m scope constraints (pendingOf g m) out := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, Bool.not_eq_true',
    List.isEmpty_iff] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, all⟩ := d
  have open_ : pendingOf g m = plan.pending := by simp only [pendingOf, p]
  refine ⟨plan, fs, ⟨p, prepare_source p, om, open_, ks, ?_⟩, cov ▸ v⟩
  rintro rfl
  obtain ⟨ex, pe⟩ : plan.view.metadata.excluded = [] ∧ plan.pending = [] := by
    rcases all with h | h
    · cases h
    · exact h
  exact ⟨by simp only [coverageOf, ex, pe, List.map_nil], open_.trans pe, plan_view p ex⟩

end SourceStatementV11
