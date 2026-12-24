import RefineStatementV11
import V11Temporal

/-!
# The v1.1 source statement with temporal properties

Unsigned and experimental. `RefineStatementV11.Claim` lists `properties` and `fairness` among what its outcome does not
cover. The claim here has every property of the source with what became of it, and two more outcomes, which
name the properties that they are about: some of them hold, or one of them fails on a fair behavior.

- `properties` stays an omission as long as one of its entries is open, and `fairness` as long as a property or
  a refinement is. `expect` always stays: it is not judged here.
- An outcome about the states, the steps or the refinements decides no property, so it keeps both settings and
  is exactly the older claim (`claim_states`). So a model that is only known to be safe never becomes `Full` here.
- That a property holds includes that the model is safe (`claim_below`). That one fails says nothing of the rest
  of the model, and leaves every other property and every refinement open.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace TemporalStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted mem_omitted settingOf)
open RefineStatementV11 (settingFor Obligation.brief)

inductive Outcome where
  /-- What `RefineStatementV11` says by the finite route. Every property stays open. -/
  | states (out : RefineStatementV11.Outcome)
  /-- The model is safe, and these properties hold of every fair behavior. A fair behavior goes on from every
  reachable state. -/
  | holds (ks : List Occurrence)
  /-- This property fails on the behavior of a lasso, which is a fair one. -/
  | refuted (k : Occurrence) (l : Loop V)

/-- Does the outcome decide the property at this place? -/
def Outcome.decides : Outcome → Occurrence → Bool
  | .states _, _ => false
  | .holds ks, k => k ∈ ks
  | .refuted k _, k' => k' = k

/-- The older outcome that leaves the same refinements open. One that a property fails decides none of them, as
one that a state fails. -/
def Outcome.older : Outcome → RefineStatementV11.Outcome
  | .states out => out
  | .holds _ => .safe
  | .refuted _ _ => .violation [] .deadlock

/-- The properties that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  (asked.map (·.1)).filter (!out.decides ·)

/-- Does the outcome cover the setting? `open_` are the properties that it leaves open, and `pending` the
refinements: a fair one is about the fairness as well. -/
def covers (asked : List (Occurrence × AskedT)) (open_ : List Occurrence) (pending : List Request) (x : Setting) :
    Bool :=
  (x.1 == "properties" && asked.any (·.1.position == x.2) && !open_.any (·.position == x.2)) ||
    (x.1 == "fairness" && !asked.isEmpty && open_.isEmpty && pending.isEmpty)

/-- What the outcome does not cover. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!covers asked (leaves out asked) pending ·)

/-- How a claim must describe the model that the source gives. `asked` has every property of the source in its
order, with what becomes of it. The rest is as in `RefineStatementV11`, by the finite route. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  prepared : prepare g m = .ok (plan, filters)
  source : plan.source = g
  refines : ∃ xs, placed g m .finite = .ok xs ∧ requests = xs.map (Obligation.brief ·.1) ∧
    pending = RefineStatementV11.leaves out.older (xs.map (·.1))
  properties : ∃ f as, answers g m = .ok (f, as) ∧ asked = as.map (·.brief)
  omissions : scope.omitted = retained plan requests pending asked out
  slots : constraints = slots filters
  steps : listing plan m = .ok steps
  reads : Reads m plan filters

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .states out => RefineStatementV11.Verdict g m .finite scope out
  | .holds ks => SafeT g m scope ks
  | .refuted k l => ViolationT g m scope k l

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests pending asked out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## Every property is accounted for -/

theorem mem_leaves {out asked k} : k ∈ leaves out asked ↔ (∃ a, (k, a) ∈ asked) ∧ out.decides k = false := by
  simp [leaves]

/-- The properties are those of the source, all of them and in its order. -/
theorem claim_properties {g m scope ks ps rs pending asked out plan fs}
    (d : Describes g m scope ks ps rs pending asked out plan fs) :
    ∃ qs, queries plan = .ok qs ∧ asked.map (·.1) = qs.map (·.at_) := by
  obtain ⟨f, as, all, rfl⟩ := d.properties
  exact ⟨_, (answers_fits d.prepared all).1, by simp [Answer.brief, Function.comp_def]⟩

/-- No two of them have the same place, so an outcome names one of them. -/
theorem claim_distinct {g m scope ks ps rs pending asked out plan fs}
    (d : Describes g m scope ks ps rs pending asked out plan fs) : (asked.map (·.1)).Nodup := by
  obtain ⟨_, read, places⟩ := claim_properties d
  exact places ▸ queries_distinct read

theorem excluded_uncovered {p : Plan} {key : String} {i e} (h : leftOut p key = .ok (some (i, e)))
    (step : key ≠ "step_properties") : (key, i) ∈ uncovered p := by
  unfold leftOut at h
  split at h
  · cases h
  · rename_i k e' s i' one
    cases h
    have mem : (Surface.ModelEntry.set k e s, i) ∈ p.view.metadata.excluded.filter (sets [key] ·.1) := by
      rw [one]
      exact List.mem_singleton.mpr rfl
    obtain ⟨mem, name⟩ := List.mem_filter.mp mem
    have name : k.text = key := by simpa [sets] using name
    exact List.mem_filter.mpr ⟨mem_omitted.mpr (.inl ⟨_, mem, by simp [settingOf, name]⟩), by simpa using step⟩
  · cases h

/-- A property is in a setting that the state semantics leaves out. -/
theorem property_uncovered {g m scope ks ps rs pending asked out plan fs}
    (d : Describes g m scope ks ps rs pending asked out plan fs) :
    ∀ a ∈ asked, ("properties", a.1.position) ∈ uncovered plan := by
  obtain ⟨qs, read, places⟩ := claim_properties d
  intro a ha
  have mem : a.1 ∈ qs.map (·.at_) := places ▸ List.mem_map.mpr ⟨a, ha, rfl⟩
  rcases queries_ok read with ⟨rfl, _⟩ | ⟨i, es, s, set, _, at_⟩
  · simp at mem
  · rw [at_] at mem
    obtain ⟨k, _, e⟩ := List.mem_map.mp mem
    exact e ▸ excluded_uncovered set (by decide)

theorem retained_other {p : Plan} {rs : List (Occurrence × Standing)} {pending} {x : Setting}
    (h : x ∈ uncovered p) (name : x.1 ≠ "refines") : x ∈ RefineStatementV11.retained p rs pending := by
  refine List.mem_filter.mpr ⟨h, ?_⟩
  simp only [Bool.or_eq_true, Bool.not_eq_true', List.any_eq_false, decide_eq_true_eq]
  exact .inl fun r _ e => name (e ▸ rfl)

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs pending asked out plan fs}
    (d : Describes g m scope ks ps rs pending asked out plan fs) {a} (ha : a ∈ asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ leaves out asked, k.position = a.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have older := retained_other (rs := rs) (pending := pending) (property_uncovered d a ha) (by simp)
  have here : asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [older, true_and, covers, here]
  simp

/-- **`fairness` is one as long as a property or a refinement is open**, and if there is no property. -/
theorem fairness_retained {g m scope ks ps rs pending asked out plan fs i}
    (d : Describes g m scope ks ps rs pending asked out plan fs) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ asked = [] ∨ leaves out asked ≠ [] ∨ pending ≠ [] := by
  rw [d.omissions, retained, List.mem_filter]
  simp only [retained_other (rs := rs) (pending := pending) set (by simp), true_and, covers]
  cases asked <;> cases pending <;> cases h : leaves out _ <;> simp_all [leaves]

/-- **Every other setting stays**, as in the older claim: `expect` is one of them. -/
theorem others_retained {g m scope ks ps rs pending asked out plan fs} {x : Setting}
    (d : Describes g m scope ks ps rs pending asked out plan fs) (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending := by
  rw [d.omissions, retained, List.mem_filter]
  simp [covers, p, f]

theorem expect_retained {g m scope ks ps rs pending asked out plan fs i}
    (d : Describes g m scope ks ps rs pending asked out plan fs) (set : ("expect", i) ∈ uncovered plan) :
    ("expect", i) ∈ scope.omitted :=
  (others_retained d (by simp) (by simp)).mpr (retained_other set (by simp))

/-! ## The older statement -/

theorem describes_older {g m scope ks ps rs pending asked out plan fs}
    (d : Describes g m scope ks ps rs pending asked out plan fs) :
    RefineStatementV11.Describes g m .finite (scopeOf (RefineStatementV11.retained plan rs pending)) ks ps rs
      pending out.older plan fs :=
  ⟨d.prepared, d.source, d.refines, scopeOf_omitted _, d.slots, d.steps, d.reads⟩

theorem covers_states {asked o pending x} : covers asked (leaves (.states o) asked) pending x = false := by
  have all : leaves (.states o) asked = asked.map (·.1) := by simp [leaves, Outcome.decides]
  rw [all, covers, Bool.or_eq_false_iff]
  constructor
  · rw [List.any_map]
    cases h : asked.any (·.1.position == x.2) <;> simp_all [Function.comp_def]
  · cases asked <;> simp

/-- **Preservation.** An outcome about the states, the steps or the refinements is the older claim, with the same
scope, and leaves every property open. So nothing that was proved before is lost, changed or promoted. -/
theorem claim_states {g m scope ks ps rs pending asked o} :
    Claim g m scope ks ps rs pending asked (.states o) ↔
      RefineStatementV11.Claim g m .finite scope ks ps rs pending o ∧
        ∃ f as, answers g m = .ok (f, as) ∧ asked = as.map (·.brief) := by
  have same : ∀ p, retained p rs pending asked (.states o) = RefineStatementV11.retained p rs pending := fun p =>
    List.filter_eq_self.mpr fun x _ => by rw [covers_states]; rfl
  constructor
  · rintro ⟨plan, fs, d, v⟩
    exact ⟨⟨plan, fs, ⟨d.prepared, d.source, d.refines, d.omissions.trans (same plan), d.slots, d.steps, d.reads⟩,
      v⟩, d.properties⟩
  · rintro ⟨⟨plan, fs, d, v⟩, asks⟩
    exact ⟨plan, fs, ⟨d.prepared, d.source, d.asked, asks, d.omissions.trans (same plan).symm, d.slots, d.steps,
      d.reads⟩, v⟩

/-- **Projection.** If properties hold, the older statement says that the model is safe. It keeps the settings
that are covered here among its omissions. -/
theorem claim_below {g m scope ks ps rs pending asked hs}
    (h : Claim g m scope ks ps rs pending asked (.holds hs)) :
    ∃ scope', RefineStatementV11.Claim g m .finite scope' ks ps rs pending .safe ∧
      ∀ x, x ∈ scope.omitted ↔
        x ∈ scope'.omitted ∧ covers asked (leaves (.holds hs) asked) pending x = false := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨_, ⟨plan, fs, describes_older d, safeR_of_safeT v⟩, fun x => ?_⟩
  rw [d.omissions, scopeOf_omitted, retained, List.mem_filter]
  simp

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' out}
    (a : Claim g m scope ks ps rs pending asked out) (b : Claim g m scope' ks' ps' rs' pending' asked' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ asked = asked' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.refines
  cases all.symm.trans all'
  obtain ⟨_, _, has, rfl⟩ := d.properties
  obtain ⟨_, _, has', rfl⟩ := e.properties
  cases has.symm.trans has'
  refine ⟨?_, d.slots.trans e.slots.symm, Except.ok.inj (d.steps.symm.trans e.steps), rfl, rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** A property that a claim says holds fails in no other claim, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' hs k l}
    (a : Claim g m scope ks ps rs pending asked (.holds hs)) (mem : k ∈ hs) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' (.refuted k l) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveT s mem v

/-- Nor has the model a failure of a state, a step or a refinement. -/
theorem claim_exclusive_states {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' hs o}
    (a : Claim g m scope ks ps rs pending asked (.holds hs))
    (b : Claim g m scope' ks' ps' rs' pending' asked' (.states o)) : o = .safe := by
  obtain ⟨_, below, _⟩ := claim_below a
  exact RefineStatementV11.claim_exclusive below (claim_states.mp b).1

theorem judged_selected {g m scope ks ps rs pending asked out plan fs c j}
    (d : Describes g m scope ks ps rs pending asked out plan fs) (read : readT g m = .ok c) (hj : j ∈ c.judged) :
    (j.at_, .selected j.form.parts) ∈ asked := by
  obtain ⟨_, as, all, standings, _⟩ := readT_parts read
  obtain ⟨_, as', all', rfl⟩ := d.properties
  cases all.symm.trans all'
  obtain ⟨_, _, _, _, _, each⟩ := attachedT d.prepared read
  obtain ⟨q, _, mem, _, _, _, _, _, _, runs, _⟩ := each j hj
  rw [runs.place, ← standings]
  exact mem

/-- A claim that a property fails names one of the source, and one that has a meaning here. -/
theorem claim_refuted {g m scope ks ps rs pending asked k l}
    (h : Claim g m scope ks ps rs pending asked (.refuted k l)) : ∃ parts, (k, .selected parts) ∈ asked := by
  obtain ⟨_, _, d, c, bound, j, hj, rfl, _⟩ := h
  exact ⟨_, judged_selected d bound.1 hj⟩

/-- So does a claim that some hold, for each of them. -/
theorem claim_holds {g m scope ks ps rs pending asked hs}
    (h : Claim g m scope ks ps rs pending asked (.holds hs)) :
    ∀ k ∈ hs, ∃ parts, (k, .selected parts) ∈ asked := by
  obtain ⟨_, _, d, c, bound, _, holds⟩ := h
  intro k hk
  obtain ⟨j, hj, rfl, _⟩ := holds k hk
  exact ⟨_, judged_selected d bound.1 hj⟩

/-- A property that fails leaves open every other one, and every refinement. -/
theorem open_refuted {g m scope ks ps rs pending asked k l plan fs}
    (d : Describes g m scope ks ps rs pending asked (.refuted k l) plan fs) :
    (∀ a ∈ asked, a.1 ≠ k → a.1 ∈ leaves (.refuted k l) asked) ∧ requests g m = .ok pending :=
  ⟨fun a ha no => mem_leaves.mpr ⟨⟨a.2, ha⟩, by simpa [Outcome.decides] using no⟩,
    RefineStatementV11.open_lifted (out := .violation [] .deadlock) (describes_older d) (by simp)⟩

/-- **Full.** A claim that omits nothing has decided every property and left no refinement open. -/
theorem recover_full {g m ks ps rs pending asked out}
    (h : Claim g m .Full ks ps rs pending asked out) : (∀ a ∈ asked, out.decides a.1 = true) ∧ pending = [] := by
  obtain ⟨plan, fs, d, _⟩ := h
  constructor
  · intro a ha
    refine Decidable.byContradiction fun no => ?_
    have no := Bool.not_eq_true _ |>.mp no
    have := (properties_retained d ha).mpr ⟨a.1, mem_leaves.mpr ⟨⟨a.2, ha⟩, no⟩, rfl⟩
    simp [Scope.omitted] at this
  · refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    have older := describes_older d
    obtain ⟨r, hr, place⟩ := RefineStatementV11.pending_requested older q hq
    have := (RefineStatementV11.refines_retained older hr).mpr ⟨q, hq, by rw [place]⟩
    rw [scopeOf_omitted, ← others_retained d (by simp [settingFor]) (by simp [settingFor])] at this
    simp [Scope.omitted] at this

/-- So a model with a property is never `Full` by its states, its steps and its refinements alone. -/
theorem states_open {g m ks ps rs pending asked o}
    (h : Claim g m .Full ks ps rs pending asked (.states o)) : asked = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun a ha => by simpa [Outcome.decides] using (recover_full h).1 a ha

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request :=
  RefineStatementV11.pendingOf g m .finite out.older

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, answers g m with
  | .ok (plan, fs), .ok xs, .ok (_, as) =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (asked = as.map (·.brief)) &&
      decide (scope.omitted =
        retained plan requests (RefineStatementV11.leaves out.older (xs.map (·.1))) asked out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _ => false

theorem claim {g m scope constraints steps requests asked coverage out}
    (d : describes g m scope constraints steps requests asked coverage out = true) (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests (pendingOf g m out) asked out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs f as p all has
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨rs, ask⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = RefineStatementV11.leaves out.older (xs.map (·.1)) := by
        simp only [pendingOf, RefineStatementV11.pendingOf, all]
      exact ⟨plan, fs, ⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, ⟨f, as, has, ask⟩, by rw [open_]; exact om, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, cov ▸ v⟩
    · cases l
  · cases d

end TemporalStatementV11
