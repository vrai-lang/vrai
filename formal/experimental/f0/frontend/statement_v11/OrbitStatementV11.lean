import StepStatementV11
import V11Orbit

/-!
# The v1.1 source statement with symmetry

Unsigned and experimental. `SourceStatementV11.Claim` lists `symmetry` among the settings that its
outcome does not cover. The claim here covers it. It names the setting and its one type, and its
outcome also says that every renaming of the atoms of that type is an automorphism of the reachable
graph, and how many concrete states that graph has at most. The states, steps and failures are those
of the unreduced model (`claim_states`). Representatives of orbits are a matter of proof, and no part of
this file.

A model with constraints, with `properties` or with several symmetric types has no claim here.
-/

namespace OrbitStatementV11
open Surface F0.V11
open F0.Loading (Plan Pending)
open SourceDraft (Setting Scope omitted)
open StepStatementV11 (Reads settingOf mem_omitted scopeOf scopeOf_omitted)

inductive Outcome where
  /-- No reachable state fails, and at most `states` are reachable, each renaming counted. -/
  | safe (states : Nat)
  /-- A trace of the unreduced model, last state first. -/
  | violation (trace : List V) (failure : SourceSem.Failure)

/-- What the outcome does not cover: every omission of the state semantics but the symmetry. -/
def uncovered (p : Plan) : List Setting := (omitted p).filter (·.1 != "symmetry")

/-- How a claim must describe the model that the source gives. `prepared` has no constraints. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (symmetry : Grouping)
    (pending : List Pending) (plan : Plan) : Prop where
  prepared : prepare g m = .ok (plan, [])
  source : plan.source = g
  omissions : scope.omitted = uncovered plan
  requests : pending = plan.pending
  setting : grouping plan = .ok symmetry
  reads : Reads m plan []

/-- The coverage is that of the state semantics, so it still has the setting. `Describes.omissions` says
what the claim omits. -/
def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .safe n => SafeO g m scope n
  | .violation tr f => ViolationO g m scope tr f

def Claim (g : Graph) (m : String) (scope : Scope) (symmetry : Grouping) (pending : List Pending)
    (out : Outcome) : Prop :=
  ∃ plan, Describes g m scope symmetry pending plan ∧ Verdict g m (coverageOf plan) out

/-- The outcome in the older statement. -/
def forget : Outcome → SourceStatementV11.Outcome
  | .safe _ => .safe
  | .violation tr f => .violation tr f

/-! ## What a claim leaves out -/

theorem symmetry_setting {e : ModelEntry × Nat} :
    isSymmetry e.1 = true ↔ (settingOf e).1 = "symmetry" := by
  obtain ⟨e, i⟩ := e
  cases e <;> simp [isSymmetry, sets, settingOf]

/-- The setting that `grouping` reads is the only omission of its name. -/
theorem grouping_at {p : Plan} {s} (h : grouping p = .ok s) {x : Setting} :
    x ∈ omitted p ∧ x.1 = "symmetry" ↔ x = ("symmetry", s.position) := by
  have only : x ∈ omitted p ∧ x.1 = "symmetry" ↔
      ∃ e ∈ p.view.metadata.excluded.filter (isSymmetry ·.1), settingOf e = x := by
    rw [mem_omitted]
    constructor
    · rintro ⟨⟨e, he, rfl⟩ | ⟨r, _, rfl⟩, name⟩
      · exact ⟨e, List.mem_filter.mpr ⟨he, symmetry_setting.mpr name⟩, rfl⟩
      · simp at name
    · rintro ⟨e, he, rfl⟩
      obtain ⟨he, name⟩ := List.mem_filter.mp he
      exact ⟨.inl ⟨e, he, rfl⟩, symmetry_setting.mp name⟩
  rw [only]
  unfold grouping at h
  split at h <;> try contradiction
  rename_i k value b i e
  have name : k.text = "symmetry" := by
    have : (Surface.ModelEntry.set k value b, i) ∈
        p.view.metadata.excluded.filter (isSymmetry ·.1) := by rw [e]; simp
    simpa [settingOf] using symmetry_setting.mp (List.mem_filter.mp this).2
  split at h <;> try contradiction
  split at h <;> try contradiction
  cases h
  simp [e, settingOf, name, eq_comm]

/-- **Nothing vanishes.** What the state semantics omits, a claim omits as well or names as its
symmetry, at the position of the setting. -/
theorem accounted {g m scope s pending plan} (d : Describes g m scope s pending plan) (x : Setting) :
    x ∈ omitted plan ↔ x ∈ scope.omitted ∨ x = ("symmetry", s.position) := by
  rw [d.omissions, ← grouping_at d.setting, uncovered, List.mem_filter]
  by_cases h : x.1 = "symmetry" <;> simp [h]

/-! ## What the claims say of each other -/

/-- Scope, symmetry and open requests are functions of the source. -/
theorem claim_fixed {g m scope scope' s s' pending pending' out out'}
    (a : Claim g m scope s pending out) (b : Claim g m scope' s' pending' out') :
    scope = scope' ∧ s = s' ∧ pending = pending' := by
  obtain ⟨p, d, _⟩ := a
  obtain ⟨q, e, _⟩ := b
  cases d.prepared.symm.trans e.prepared
  refine ⟨?_, Except.ok.inj (d.setting.symm.trans e.setting), d.requests.trans e.requests.symm⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- A model that is safe has no counterexample, under any description. -/
theorem claim_exclusive {g m scope scope' s s' pending pending' n tr f}
    (a : Claim g m scope s pending (.safe n)) : ¬ Claim g m scope' s' pending' (.violation tr f) := by
  obtain ⟨_, _, v⟩ := a
  rintro ⟨_, _, w⟩
  exact exclusiveO v w

/-- The symmetry that a claim names is the one that its outcome is about. -/
theorem claim_symmetry {g m scope s pending out} (h : Claim g m scope s pending out) {o}
    (r : readO g m = .ok o) : s = o.symmetry := by
  obtain ⟨plan, d, _⟩ := h
  exact Except.ok.inj (d.setting.symm.trans (readO_symmetry r d.prepared))

/-- No claim counts past the cap, and its count is of concrete states. -/
theorem claim_capped {g m scope s pending n} (h : Claim g m scope s pending (.safe n)) :
    n ≤ 2000 ∧ ∃ o, readO g m = .ok o ∧
      ∃ vs : List V, vs.length = n ∧ ∀ v, Reached o.context.base v → v ∈ vs := by
  obtain ⟨_, _, o, b, v⟩ := h
  exact ⟨v.few.1, o, b.1, v.few.2⟩

/-- A claim that omits nothing leaves no request open, and all that the state semantics leaves out of
the model is the symmetry. -/
theorem recover_full {g m s pending out} (h : Claim g m .Full s pending out) :
    ∃ plan, Describes g m .Full s pending plan ∧ pending = [] ∧
      ∀ e ∈ plan.view.metadata.excluded, settingOf e = ("symmetry", s.position) := by
  obtain ⟨plan, d, _⟩ := h
  have all := accounted d
  simp only [Scope.omitted, List.not_mem_nil, false_or] at all
  refine ⟨plan, d, ?_, fun e he => (all _).mp (mem_omitted.mpr (.inl ⟨e, he, rfl⟩))⟩
  rw [d.requests]
  refine List.eq_nil_iff_forall_not_mem.mpr fun r hr => ?_
  have := (all _).mp (mem_omitted.mpr (.inr ⟨r, hr, rfl⟩))
  simp at this

/-- **The unreduced model.** A claim is also one of the older statement, about the same trace or the same
safety, which lists the symmetry as an omission. -/
theorem claim_states {g m scope s pending out} (h : Claim g m scope s pending out) :
    ∃ scope', SourceStatementV11.Claim g m scope' [] pending (forget out) ∧
      ∀ x, x ∈ scope'.omitted ↔ x ∈ scope.omitted ∨ x = ("symmetry", s.position) := by
  obtain ⟨plan, d, v⟩ := h
  refine ⟨scopeOf (omitted plan), ⟨plan, [], ?_, ?_⟩, fun x => ?_⟩
  · rw [d.requests]
    exact StepStatementV11.older d.prepared (scopeOf_omitted _)
  · cases out with
    | safe n => exact safeC_of_safeO v
    | violation => exact violationC_of_violationO v
  · rw [scopeOf_omitted]
    exact accounted d x

/-! ## Claims from proofs -/

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (symmetry : Grouping)
    (coverage : F0.Canonical.Coverage) : Bool :=
  match prepare g m with
  | .ok (plan, []) => decide (scope.omitted = uncovered plan) && decide (coverageOf plan = coverage) &&
      match grouping plan with | .ok s => decide (s = symmetry) | .error _ => false
  | _ => false

theorem claim {g m scope symmetry coverage out} (d : describes g m scope symmetry coverage = true)
    (v : Verdict g m coverage out) :
    Claim g m scope symmetry (SourceStatementV11.pendingOf g m) out := by
  unfold describes at d
  split at d
  · rename_i plan p
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨om, cov⟩, l⟩ := d
    split at l
    · rename_i s e
      exact ⟨plan, ⟨p, prepare_source p, om, by simp only [SourceStatementV11.pendingOf, p],
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, cov ▸ v⟩
    · cases l
  · cases d

end OrbitStatementV11
