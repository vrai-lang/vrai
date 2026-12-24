import SourceStatementV11
import V11Step

/-!
# The v1.1 source statement with step properties

Unsigned and experimental. `SourceStatementV11.Claim` lists `step_properties` among the settings that
its outcome does not cover. The claim here covers them. It names the setting and the methods it
lists, and its outcome is about every step as well. Everything else is as in `SourceStatementV11`,
which does not change: without the setting the two claims say the same (`claim_free`), and with it
a safe claim here gives the older one, omission and all (`claim_states`).
-/

namespace StepStatementV11
open Surface F0.V11
open F0.Loading (Plan Pending)
open SourceDraft (Setting Scope omitted)
open SourceStatementV11 (slots)

inductive Outcome where
  | safe
  /-- A state fails. This is the violation of `SourceStatementV11`, with the same meaning. -/
  | violation (trace : List V) (failure : SourceSem.Failure)
  /-- The last step of the trace fails, last state first. The constraints admit all but the last state,
  and may exclude that one. -/
  | stepViolation (trace : List V) (failure : StepFailure)

/-- What the outcome does not cover: every omission of the state semantics but the step properties. -/
def uncovered (p : Plan) : List Setting := (omitted p).filter (·.1 != "step_properties")

/-- The graph that the loader reads is a function of the canonical one: the entries of the model that
are omitted or constraints are taken out, and nothing else changes. -/
def Reads (m : String) (plan : Plan) (filters : List Filter) : Prop :=
  plan.view.graph =
    let base := if filters.isEmpty then plan.canonical else strip plan.canonical m
    let kept := plan.view.metadata.checked.map (·.1)
    if plan.view.metadata.excluded.isEmpty then base else
    Frontend.replaceEntries base m (if filters.isEmpty then kept else kept.filter (!isFilter ·))

/-- How a claim must describe the model that the source gives. `properties` is the setting as the
source has it, an empty list too, and `none` if the model does not set it. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (pending : List Pending) (plan : Plan) (filters : List Filter) :
    Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  omissions : scope.omitted = uncovered plan
  requests : pending = plan.pending
  slots : constraints = slots filters
  steps : listing plan m = .ok properties
  reads : Reads m plan filters

/-- The coverage is that of the state semantics, which is about the same program with and without step
properties. So it still has the setting. `Describes.omissions` says what the claim omits. -/
def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .safe => SafeS g m scope
  | .violation tr f => ViolationC g m scope tr f
  | .stepViolation tr f => ViolationS g m scope tr f

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (pending : List Pending) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints properties pending plan filters ∧
    Verdict g m (coverageOf plan) out

/-- An outcome of the older statement, as one of this. -/
def lift : SourceStatementV11.Outcome → Outcome
  | .safe => .safe
  | .violation tr f => .violation tr f

/-! ## What a claim leaves out -/

/-- `omitted` only sorts. The insertion is private to v1.0, so this takes its two equations. -/
theorem sorted_mem {f : Setting → List Setting → List Setting} (nil : ∀ y, f y [] = [y])
    (cons : ∀ y z zs, f y (z :: zs) = if y.2 ≤ z.2 then y :: z :: zs else z :: f y zs) {x} :
    ∀ xs : List Setting, x ∈ xs.foldr f [] ↔ x ∈ xs := by
  have one : ∀ y ys, x ∈ f y ys ↔ x = y ∨ x ∈ ys := by
    intro y ys
    induction ys with
    | nil => simp [nil]
    | cons z zs ih =>
      rw [cons]
      split
      · simp
      · simp only [List.mem_cons, ih]
        exact or_left_comm
  intro xs
  induction xs with
  | nil => simp
  | cons y ys ih => simp only [List.foldr_cons, one, ih, List.mem_cons]

def settingOf : ModelEntry × Nat → Setting
  | (.set k .., i) => (k.text, i)
  | (_, i) => ("?", i)

theorem mem_omitted {p : Plan} {x} : x ∈ omitted p ↔
    (∃ e ∈ p.view.metadata.excluded, settingOf e = x) ∨ ∃ r ∈ p.pending, ("refines", r.position) = x := by
  unfold omitted SourceDraft.orderedOmissions
  refine (sorted_mem (by intros; rfl) (by intros; rfl) _).trans ?_
  simp only [List.mem_append, List.mem_eraseDups, List.mem_map]
  rfl

theorem omitted_nil {p : Plan} (h : omitted p = []) :
    p.view.metadata.excluded = [] ∧ p.pending = [] := by
  have none : ∀ x, x ∉ omitted p := by simp [h]
  constructor
  · exact List.eq_nil_iff_forall_not_mem.mpr fun e he => none _ (mem_omitted.mpr (.inl ⟨e, he, rfl⟩))
  · exact List.eq_nil_iff_forall_not_mem.mpr fun r hr => none _ (mem_omitted.mpr (.inr ⟨r, hr, rfl⟩))

theorem step_setting {e : ModelEntry × Nat} :
    isStepSetting e.1 = true ↔ (settingOf e).1 = "step_properties" := by
  obtain ⟨e, i⟩ := e
  cases e <;> simp [isStepSetting, sets, settingOf]

/-- The setting that `listing` reads is the only omission of its name. -/
theorem listing_at {p : Plan} {m l} (h : listing p m = .ok l) {x : Setting} :
    x ∈ omitted p ∧ x.1 = "step_properties" ↔ ∃ k, l = some k ∧ x = ("step_properties", k.position) := by
  have only : x ∈ omitted p ∧ x.1 = "step_properties" ↔
      ∃ e ∈ p.view.metadata.excluded.filter (isStepSetting ·.1), settingOf e = x := by
    rw [mem_omitted]
    constructor
    · rintro ⟨⟨e, he, rfl⟩ | ⟨r, _, rfl⟩, name⟩
      · exact ⟨e, List.mem_filter.mpr ⟨he, step_setting.mpr name⟩, rfl⟩
      · simp at name
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, name⟩ := List.mem_filter.mp he
      exact ⟨.inl ⟨e, he, rfl⟩, step_setting.mp name⟩
  rw [only]
  unfold listing at h
  split at h
  · rename_i e
    cases h
    simp [e]
  · rename_i k xs a b i e
    have name : k.text = "step_properties" := by
      have : (Surface.ModelEntry.set k (.mk (.seq xs) a) b, i) ∈
          p.view.metadata.excluded.filter (isStepSetting ·.1) := by rw [e]; simp
      simpa [settingOf] using step_setting.mp (List.mem_filter.mp this).2
    simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
    repeat' first
      | contradiction
      | (cases h; simp [e, settingOf, name, eq_comm]; done)
      | split at h
  · cases h

/-- **Nothing vanishes.** What the state semantics omits, a claim omits as well or names as its step
properties, at the position of the setting. -/
theorem accounted {g m scope ks ps pending plan fs}
    (d : Describes g m scope ks ps pending plan fs) (x : Setting) :
    x ∈ omitted plan ↔
      x ∈ scope.omitted ∨ ∃ l, ps = some l ∧ x = ("step_properties", l.position) := by
  rw [d.omissions, ← listing_at d.steps, uncovered, List.mem_filter]
  by_cases h : x.1 = "step_properties" <;> simp [h]

/-! ## The reader takes out what the claim lists, and no more -/

theorem parts_checked (es : List ModelEntry) :
    (parts es).checked.map (·.1) = es.filter (!omits ·) := by
  change (es.zipIdx.filter ((fun e => !omits e) ∘ Prod.fst)).map Prod.fst = _
  rw [← List.filter_map, List.zipIdx_map_fst]

theorem parts_empty (es : List ModelEntry) : (parts es).excluded.isEmpty = !es.any omits := by
  cases h : es.any omits with
  | false =>
    have : (parts es).excluded = [] := by
      rw [List.any_eq_false] at h
      simp only [parts, List.filter_eq_nil_iff]
      rintro ⟨e, i⟩ m
      exact h e (List.mem_of_getElem? (List.mk_mem_zipIdx_iff_getElem?.mp m))
    simp [this]
  | true =>
    cases k : (parts es).excluded with
    | nil => rw [parts_omits k] at h; cases h
    | cons => rfl

theorem omits_filter {e} (h : isFilter e = true) : omits e = false := by
  cases e with
  | set k v s =>
    simp only [isFilter, Bool.or_eq_true, beq_iff_eq] at h
    rcases h with h | h <;> simp [omits, Frontend.excluded, sets, h]
  | _ => cases h

theorem viewOf_reads (base : Graph) (m : String) (es : List ModelEntry) :
    viewOf base m es = if (parts es).excluded.isEmpty then base else
      Frontend.replaceEntries base m ((parts es).checked.map (·.1)) := by
  rw [parts_empty, parts_checked, viewOf]
  cases es.any omits <;> rfl

theorem viewOf_strip (base : Graph) (m : String) (es : List ModelEntry) :
    viewOf base m (es.filter (!isFilter ·)) = if (parts es).excluded.isEmpty then base else
      Frontend.replaceEntries base m (((parts es).checked.map (·.1)).filter (!isFilter ·)) := by
  have same : (es.filter (!isFilter ·)).any omits = es.any omits := by
    rw [Bool.eq_iff_iff]
    simp only [List.any_eq_true, List.mem_filter, Bool.not_eq_true']
    constructor
    · rintro ⟨e, ⟨he, _⟩, h⟩
      exact ⟨e, he, h⟩
    · rintro ⟨e, he, h⟩
      refine ⟨e, ⟨he, ?_⟩, h⟩
      cases k : isFilter e
      · rfl
      · rw [omits_filter k] at h; cases h
  rw [parts_empty, parts_checked, viewOf, same]
  cases es.any omits
  · rfl
  · simp only [ite_true, Bool.not_true, Bool.false_eq_true, ite_false, List.filter_filter,
      Bool.and_comm]

theorem view_reads (g : Graph) (m : String) (es : List ModelEntry) :
    (Frontend.view g m es).graph = if (Frontend.view g m es).metadata.excluded.isEmpty then g else
      Frontend.replaceEntries g m ((Frontend.view g m es).metadata.checked.map (·.1)) := by
  simp only [Frontend.view, Frontend.retains]

theorem prior_reads {g m plan} (h : F0.Loading.prepare g m = .ok plan) : Reads m plan [] := by
  unfold F0.Loading.prepare at h
  simp only [Bind.bind, Except.bind, Pure.pure, Except.pure] at h
  repeat' first
    | contradiction
    | (cases h; exact view_reads _ _ _)
    | (cases h
       rename_i e
       obtain ⟨_, _, _, _, _, _, k⟩ := Frontend.exact_view e
       cases k
       exact view_reads _ _ _)
    | split at h

theorem admit_reads {g m plan} (h : admit g m = .ok plan) : Reads m plan [] := by
  unfold admit at h
  split at h
  · rename_i e
    cases h
    exact prior_reads e
  · simp only [Bind.bind, Except.bind] at h
    split at h <;> try contradiction
    obtain ⟨_, flat, view⟩ := planOf_shape h
    unfold Reads
    rw [view, flat]
    exact viewOf_reads _ _ _

theorem prepare_reads {g m plan fs} (h : prepare g m = .ok (plan, fs)) : Reads m plan fs := by
  rcases prepare_cases h with ⟨read, rfl⟩ | ⟨some, _, es, view⟩
  · exact admit_reads read
  · cases fs with
    | nil => exact absurd rfl some
    | cons =>
      unfold Reads
      rw [view]
      exact viewOf_strip _ _ _

/-! ## What the claims say of each other -/

/-- Scope, constraints, step properties and open requests are functions of the source. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' pending pending' out out'}
    (a : Claim g m scope ks ps pending out) (b : Claim g m scope' ks' ps' pending' out') :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ pending = pending' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  refine ⟨?_, d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps),
    d.requests.trans e.requests.symm⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- A model that is safe has neither a failing state nor a failing step, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' pending pending' out}
    (a : Claim g m scope ks ps pending .safe) (b : Claim g m scope' ks' ps' pending' out) :
    out = .safe := by
  obtain ⟨_, _, _, s⟩ := a
  obtain ⟨_, _, _, v⟩ := b
  cases out with
  | safe => rfl
  | violation => exact absurd v (exclusiveS_state s)
  | stepViolation => exact absurd v (exclusiveS s)

/-- The properties named are those that the program judges, all of them and in the same order. By
`attachedS`, each is the function that its entry names. -/
theorem claim_steps {g m scope ks ps pending out} (h : Claim g m scope ks ps pending out) {s}
    (r : readS g m = .ok s) :
    ps = s.setting ∧ s.properties.map (·.name) = (ps.map (·.names)).getD [] := by
  obtain ⟨plan, fs, d, _⟩ := h
  obtain ⟨set, names, _⟩ := attachedS d.prepared r
  cases Except.ok.inj (d.steps.symm.trans set)
  exact ⟨rfl, names⟩

/-- A claim that omits nothing leaves no request open, and all that the state semantics leaves out of
the model is the setting that the claim names. -/
theorem recover_full {g m ks ps pending out} (h : Claim g m .Full ks ps pending out) :
    ∃ plan fs, Describes g m .Full ks ps pending plan fs ∧ pending = [] ∧
      ∀ e ∈ plan.view.metadata.excluded, ∃ l, ps = some l ∧ settingOf e = ("step_properties", l.position) := by
  obtain ⟨plan, fs, d, _⟩ := h
  have all := accounted d
  simp only [Scope.omitted, List.not_mem_nil, false_or] at all
  refine ⟨plan, fs, d, ?_, fun e he => (all _).mp (mem_omitted.mpr (.inl ⟨e, he, rfl⟩))⟩
  rw [d.requests]
  refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
  obtain ⟨l, _, k⟩ := (all _).mp (mem_omitted.mpr (.inr ⟨r, hr, rfl⟩))
  simp at k

def scopeOf : List Setting → Scope
  | [] => .Full
  | x :: xs => .Projected x xs

theorem scopeOf_omitted (xs : List Setting) : (scopeOf xs).omitted = xs := by cases xs <;> rfl

theorem older {g m plan fs scope} (p : prepare g m = .ok (plan, fs))
    (om : scope.omitted = omitted plan) :
    SourceStatementV11.Describes g m scope (slots fs) plan.pending plan fs := by
  refine ⟨p, prepare_source p, om, rfl, rfl, ?_⟩
  rintro rfl
  obtain ⟨ex, pe⟩ := omitted_nil om.symm
  exact ⟨by simp only [coverageOf, ex, pe, List.map_nil], pe, SourceStatementV11.plan_view p ex⟩

/-- A claim about the states is also one of the older statement, which lists the step properties as an
omission. So nothing that was proved before is lost or changed. -/
theorem claim_states {g m scope ks ps pending out} (h : Claim g m scope ks ps pending (lift out)) :
    ∃ scope', SourceStatementV11.Claim g m scope' ks pending out ∧
      ∀ x, x ∈ scope'.omitted ↔
        x ∈ scope.omitted ∨ ∃ l, ps = some l ∧ x = ("step_properties", l.position) := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨scopeOf (omitted plan), ⟨plan, fs, ?_, ?_⟩, fun x => ?_⟩
  · rw [d.slots, d.requests]
    exact older d.prepared (scopeOf_omitted _)
  · cases out with
    | safe => exact safeC_of_safeS v
    | violation => exact v
  · rw [scopeOf_omitted]
    exact accounted d x

/-- **Preservation.** For a model that does not set `step_properties`, a claim here is a claim of the
older statement, with the same scope, constraints, requests and outcome. No step of it fails. -/
theorem claim_free {g m scope ks ps pending out} (free : StepFree g m) :
    Claim g m scope ks ps pending out ↔
      ps = none ∧ ∃ o, out = lift o ∧ SourceStatementV11.Claim g m scope ks pending o := by
  obtain ⟨plan, fs, p, l⟩ := free
  have all : uncovered plan = omitted plan := by
    refine List.filter_eq_self.mpr fun x hx => ?_
    have := (listing_at l (x := x)).mp
    simp only [reduceCtorEq, false_and, exists_false, imp_false, not_and] at this
    simpa using this hx
  constructor
  · rintro ⟨q, gs, d, v⟩
    cases p.symm.trans d.prepared
    have older := older p (d.omissions.trans all)
    rw [← d.slots, ← d.requests] at older
    refine ⟨Except.ok.inj (d.steps.symm.trans l), ?_⟩
    cases out with
    | safe => exact ⟨.safe, rfl, plan, fs, older, safeC_of_safeS v⟩
    | violation tr f => exact ⟨.violation tr f, rfl, plan, fs, older, v⟩
    | stepViolation => exact absurd v (violationS_free ⟨plan, fs, p, l⟩)
  · rintro ⟨rfl, o, rfl, q, gs, d, v⟩
    cases p.symm.trans d.prepared
    refine ⟨plan, fs, ⟨p, d.source, d.omissions.trans all.symm, d.requests, d.slots, l,
      prepare_reads p⟩, ?_⟩
    cases o with
    | safe => exact (safeS_free ⟨plan, fs, p, l⟩).mpr v
    | violation => exact v

/-! ## Claims from proofs -/

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting)
    (properties : Option Listing) (coverage : F0.Canonical.Coverage) : Bool :=
  match prepare g m with
  | .error _ => false
  | .ok (plan, fs) => decide (scope.omitted = uncovered plan) && decide (constraints = slots fs) &&
      decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = properties) | .error _ => false

theorem claim {g m scope constraints properties coverage out}
    (d : describes g m scope constraints properties coverage = true) (v : Verdict g m coverage out) :
    Claim g m scope constraints properties (SourceStatementV11.pendingOf g m) out := by
  unfold describes at d
  split at d
  · cases d
  rename_i plan fs p
  simp only [Bool.and_eq_true, decide_eq_true_eq] at d
  obtain ⟨⟨⟨om, ks⟩, cov⟩, l⟩ := d
  split at l
  · rename_i l' e
    refine ⟨plan, fs, ⟨p, prepare_source p, om, by simp only [SourceStatementV11.pendingOf, p], ks,
      of_decide_eq_true l ▸ e, prepare_reads p⟩, cov ▸ v⟩
  · cases l

end StepStatementV11
