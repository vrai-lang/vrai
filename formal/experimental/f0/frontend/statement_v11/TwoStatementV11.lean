import TemporalStatementV11
import V11Two

/-!
# The v1.1 source statement with binders and predicates of a step in properties

Unsigned and experimental. `TemporalStatementV11.Claim` lists every property of the source, and calls those
"unsupported" that it has no meaning for. The claim here is that claim, with a list of the ones that `V11Two` reads
nevertheless, and with two more outcomes about them.

- `asked` is unchanged. `paired` has the places of the properties that are judged here. Each of them is unsupported in
  `asked` (`paired_unread`), so no property has two meanings.
- An older outcome is exactly the older claim (`claim_older`). It decides none of these properties.
- That properties hold includes that the model is safe and that the older ones among them hold (`claim_below`). That one
  fails leaves every other property and every refinement open.
- `properties` stays an omission as long as one of its entries is open. `expect` always stays: it is not judged here.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace TwoStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)
open TemporalStatementV11 (retained_other property_uncovered)

inductive Outcome where
  /-- What `TemporalStatementV11` says. Every property that is judged here stays open. -/
  | older (out : TemporalStatementV11.Outcome)
  /-- The model is safe, the properties `ks` of `TemporalStatementV11` hold, and so do the properties `ps` that are judged
  here. -/
  | holds (ks ps : List Occurrence)
  /-- This property, which is judged here, fails on the behavior of a lasso. -/
  | refuted (k : Occurrence) (l : Loop V)

/-- Does the outcome decide the property at this place? -/
def Outcome.decides : Outcome → Occurrence → Bool
  | .older out, k => out.decides k
  | .holds ks ps, k => k ∈ ks || k ∈ ps
  | .refuted k _, k' => k' = k

/-- The older outcome that leaves the same refinements open. -/
def Outcome.below : Outcome → TemporalStatementV11.Outcome
  | .older out => out
  | .holds ks _ => .holds ks
  | .refuted k l => .refuted k l

/-- The properties that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  (asked.map (·.1)).filter (!out.decides ·)

/-- What the outcome does not cover, by the rule of `TemporalStatementV11` for the properties that are open here. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!TemporalStatementV11.covers asked (leaves out asked) pending ·)

/-- How a claim must describe the model that the source gives. All but `paired` and the scope is as in
`TemporalStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (paired : List Occurrence) (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  below : TemporalStatementV11.Describes g m
    (scopeOf (TemporalStatementV11.retained plan requests pending asked out.below)) constraints steps requests pending
    asked out.below plan filters
  paired : ∃ js, pairing g m = .ok js ∧ paired = js.map (·.at_)
  omissions : scope.omitted = retained plan requests pending asked out

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => TemporalStatementV11.Verdict g m scope out
  | .holds ks ps => SafeTwo g m scope ks ps
  | .refuted k l => ViolationTwo g m scope k l

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (paired : List Occurrence) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests pending asked paired out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## Every property is accounted for -/

theorem mem_leaves {out asked k} : k ∈ leaves out asked ↔ (∃ a, (k, a) ∈ asked) ∧ out.decides k = false := by
  simp [leaves]

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs pending asked ts out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) {a} (ha : a ∈ asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ leaves out asked, k.position = a.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have older := retained_other (rs := rs) (pending := pending) (property_uncovered d.below a ha) (by simp)
  have here : asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [older, true_and, TemporalStatementV11.covers, here]
  simp

/-- **`fairness` is one as long as a property or a refinement is open**, and if there is no property. -/
theorem fairness_retained {g m scope ks ps rs pending asked ts out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ asked = [] ∨ leaves out asked ≠ [] ∨ pending ≠ [] := by
  rw [d.omissions, retained, List.mem_filter]
  simp only [retained_other (rs := rs) (pending := pending) set (by simp), true_and, TemporalStatementV11.covers]
  cases asked <;> cases pending <;> cases h : leaves out _ <;> simp_all [leaves]

/-- **Every other setting stays**, as in the older claims. -/
theorem others_retained {g m scope ks ps rs pending asked ts out plan fs} {x : Setting}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending := by
  rw [d.omissions, retained, List.mem_filter]
  simp [TemporalStatementV11.covers, p, f]

/-- **`expect` is never covered**, whatever the outcome is. -/
theorem expect_retained {g m scope ks ps rs pending asked ts out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) (set : ("expect", i) ∈ uncovered plan) :
    ("expect", i) ∈ scope.omitted :=
  (others_retained d (by simp) (by simp)).mpr (retained_other set (by simp))

/-- **What is judged here had no meaning before.** Each such property is one of the source, and the older reader calls
it unsupported. -/
theorem paired_unread {g m scope ks ps rs pending asked ts out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts out plan fs) :
    ∀ k ∈ ts, ∃ w, (k, .unsupported w) ∈ asked := by
  obtain ⟨js, read, rfl⟩ := d.paired
  obtain ⟨f, as, all, rfl⟩ := d.below.properties
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  obtain ⟨a, ha, open_, env, defs, state, made⟩ := pairing_reads all read j hj
  have place : j.at_ = a.query.at_ := by
    simp only [judgedOfTwo, Bind.bind, Except.bind, Pure.pure, Except.pure] at made
    split at made <;> try contradiction
    split at made <;> try contradiction
    cases made
    rfl
  unfold Answer.unread at open_
  split at open_
  · rename_i w e
    exact ⟨w, List.mem_map.mpr ⟨a, ha, by simp [Answer.brief, e, place]⟩⟩
  · cases open_

/-! ## The older statement -/

/-- **Preservation.** An older outcome is the older claim, with the same scope, and leaves open every property that is
judged here. -/
theorem claim_older {g m scope ks ps rs pending asked ts o} :
    Claim g m scope ks ps rs pending asked ts (.older o) ↔
      TemporalStatementV11.Claim g m scope ks ps rs pending asked o ∧
        ∃ js, pairing g m = .ok js ∧ ts = js.map (·.at_) := by
  constructor
  · rintro ⟨plan, fs, ⟨b, t, om⟩, v⟩
    exact ⟨⟨plan, fs, ⟨b.prepared, b.source, b.refines, b.properties, om, b.slots, b.steps, b.reads⟩, v⟩, t⟩
  · rintro ⟨⟨plan, fs, b, v⟩, t⟩
    exact ⟨plan, fs, ⟨⟨b.prepared, b.source, b.refines, b.properties, scopeOf_omitted _, b.slots, b.steps, b.reads⟩, t,
      b.omissions⟩, v⟩

/-- **Projection.** If properties hold, the older statement says so of the older ones among them, and that the model is
safe. -/
theorem claim_below {g m scope ks ps rs pending asked ts hs ls}
    (h : Claim g m scope ks ps rs pending asked ts (.holds hs ls)) :
    ∃ scope', TemporalStatementV11.Claim g m scope' ks ps rs pending asked (.holds hs) := by
  obtain ⟨plan, fs, d, v⟩ := h
  exact ⟨_, plan, fs, d.below, v.1⟩

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request := TemporalStatementV11.pendingOf g m out.below

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT)) (paired : List Occurrence)
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, answers g m, pairing g m with
  | .ok (plan, fs), .ok xs, .ok (_, as), .ok js =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (asked = as.map (·.brief)) &&
      decide (paired = js.map (·.at_)) &&
      decide (scope.omitted =
        retained plan requests (RefineStatementV11.leaves out.below.older (xs.map (·.1))) asked out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _ => false

theorem claim {g m scope constraints steps requests asked paired coverage out}
    (d : describes g m scope constraints steps requests asked paired coverage out = true)
    (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests (pendingOf g m out) asked paired out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs f as js p all has read
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨⟨rs, ask⟩, ts⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = RefineStatementV11.leaves out.below.older (xs.map (·.1)) := by
        simp only [pendingOf, TemporalStatementV11.pendingOf, RefineStatementV11.pendingOf, all]
      exact ⟨plan, fs, ⟨⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, ⟨f, as, has, ask⟩, scopeOf_omitted _, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, ⟨js, read, ts⟩, by rw [open_]; exact om⟩, cov ▸ v⟩
    · cases l
  · cases d

end TwoStatementV11
