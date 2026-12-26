import TemporalStatementV11
import V11Confined

/-!
# The v1.1 source statement with properties within constraints

Unsigned and experimental. `TemporalStatementV11.Claim` lists every property of the source, and calls those of a model with
constraints "constrained". The claim here is that claim, with a list of what becomes of each by `V11Confined`, and with three more
outcomes about them.

- `asked` is unchanged. `confined` has every property once more, with the parts of each that is judged here. Each of those is
  "constrained" in `asked` (`confined_unread`), so no property has two meanings.
- An older outcome is exactly the older claim (`claim_older`). It decides none of these properties.
- That properties hold includes that the model is safe within its constraints (`claim_below`). That one fails leaves every other
  property and every refinement open.
- A claim always lists the constraints (`claim_constrained`). So a model whose properties are all decided here is full only
  within them, and never without that word.
- `properties` stays an omission as long as one of its entries is open. `expect` always stays: it is not judged here.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace ConfinedStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)
open TemporalStatementV11 (retained_other property_uncovered)

inductive Outcome where
  /-- What `TemporalStatementV11` says. Every property of a model with constraints stays open. -/
  | older (out : TemporalStatementV11.Outcome)
  /-- The model is safe within its constraints, and these properties hold there. -/
  | holds (ks : List Occurrence)
  /-- This property fails at the end of a trace, last state first: at a start, at a state or on a step, also one that a
  constraint excludes. -/
  | broken (k : Occurrence) (tr : List V)
  /-- This property fails on the behavior of a lasso, which is a fair one within the constraints. -/
  | refuted (k : Occurrence) (l : Loop V)

/-- Does the outcome decide the property at this place? -/
def Outcome.decides : Outcome → Occurrence → Bool
  | .older out, k => out.decides k
  | .holds ks, k => k ∈ ks
  | .broken k _, k' | .refuted k _, k' => k' = k

/-- The older outcome that leaves the same refinements open. -/
def Outcome.below : Outcome → TemporalStatementV11.Outcome
  | .older out => out
  | .holds _ => .states .safe
  | .broken _ _ | .refuted _ _ => .states (.violation [] .deadlock)

/-- The properties that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  (asked.map (·.1)).filter (!out.decides ·)

/-- What the outcome does not cover, by the rule of `TemporalStatementV11` for the properties that are open here. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!TemporalStatementV11.covers asked (leaves out asked) pending ·)

/-- How a claim must describe the model that the source gives. All but `confined` and the scope is as in
`TemporalStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (confined : List (Occurrence × AskedQ)) (out : Outcome) (plan : Plan) (filters : List Filter) : Prop where
  below : TemporalStatementV11.Describes g m
    (scopeOf (TemporalStatementV11.retained plan requests pending asked out.below)) constraints steps requests pending
    asked out.below plan filters
  confined : ∃ x as, F0.V11.confined g m = .ok (x, as) ∧ confined = as.map (·.brief)
  omissions : scope.omitted = retained plan requests pending asked out

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => TemporalStatementV11.Verdict g m scope out
  | .holds ks => SafeQ g m scope ks
  | .broken k tr => BrokenQ g m scope k tr
  | .refuted k l => RefutedQ g m scope k l

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (confined : List (Occurrence × AskedQ)) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests pending asked confined out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## Every property is accounted for -/

theorem mem_leaves {out asked k} : k ∈ leaves out asked ↔ (∃ a, (k, a) ∈ asked) ∧ out.decides k = false := by
  simp [leaves]

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs pending asked cs out plan fs}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) {a} (ha : a ∈ asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ leaves out asked, k.position = a.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have older := retained_other (rs := rs) (pending := pending) (property_uncovered d.below a ha) (by simp)
  have here : asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [older, true_and, TemporalStatementV11.covers, here]
  simp

/-- **`fairness` is one as long as a property or a refinement is open**, and if there is no property. -/
theorem fairness_retained {g m scope ks ps rs pending asked cs out plan fs i}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ asked = [] ∨ leaves out asked ≠ [] ∨ pending ≠ [] := by
  rw [d.omissions, retained, List.mem_filter]
  simp only [retained_other (rs := rs) (pending := pending) set (by simp), true_and, TemporalStatementV11.covers]
  cases asked <;> cases pending <;> cases h : leaves out _ <;> simp_all [leaves]

/-- **Every other setting stays**, as in the older claims. -/
theorem others_retained {g m scope ks ps rs pending asked cs out plan fs} {x : Setting}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending := by
  rw [d.omissions, retained, List.mem_filter]
  simp [TemporalStatementV11.covers, p, f]

/-- **`expect` is never covered**, whatever the outcome is. -/
theorem expect_retained {g m scope ks ps rs pending asked cs out plan fs i}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) (set : ("expect", i) ∈ uncovered plan) :
    ("expect", i) ∈ scope.omitted :=
  (others_retained d (by simp) (by simp)).mpr (retained_other set (by simp))

/-- The list here has the properties of the older one, all of them and in its order. -/
theorem confined_all {g m scope ks ps rs pending asked cs out plan fs}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) : cs.map (·.1) = asked.map (·.1) := by
  obtain ⟨x, as, read, rfl⟩ := d.confined
  obtain ⟨qs, asks, places⟩ := TemporalStatementV11.claim_properties d.below
  cases asks.symm.trans (confined_fits d.below.prepared read).1
  simp [places, AnswerQ.brief, Function.comp_def]

/-- **What is judged here had no meaning before.** The model has constraints, and the older reader judges none of its
properties. -/
theorem confined_unread {g m scope ks ps rs pending asked cs out plan fs}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) {k parts} (h : (k, .selected parts) ∈ cs) :
    fs ≠ [] ∧ ∀ a ∈ asked, a.2.judged = false := by
  obtain ⟨x, as, read, rfl⟩ := d.confined
  obtain ⟨_, fits, some_⟩ := confined_fits d.below.prepared read
  have limited : fs ≠ [] := by
    obtain ⟨a, ha, e⟩ := List.mem_map.mp h
    refine some_ ⟨a, ha, ?_⟩
    have fit := fits a ha
    unfold AnswerQ.Fits at fit
    split at fit
    · rw [(Prod.mk.inj e).2] at fit
      cases fit
    · rename_i e
      simp [e]
  refine ⟨limited, ?_⟩
  obtain ⟨f, bs, all, rfl⟩ := d.below.properties
  obtain ⟨_, each, only⟩ := answers_fits d.below.prepared all
  intro a ha
  obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
  have fit := each b hb
  unfold Answer.Fits at fit
  split at fit
  · exact fit
  · rename_i e
    exact absurd (only ⟨b, hb, by simp [e]⟩) limited

/-! ## The older statement -/

/-- **Preservation.** An older outcome is the older claim, with the same scope, and leaves open every property that is
judged here. So nothing that was proved before is lost, changed or promoted. -/
theorem claim_older {g m scope ks ps rs pending asked cs o} :
    Claim g m scope ks ps rs pending asked cs (.older o) ↔
      TemporalStatementV11.Claim g m scope ks ps rs pending asked o ∧
        ∃ x as, F0.V11.confined g m = .ok (x, as) ∧ cs = as.map (·.brief) := by
  constructor
  · rintro ⟨plan, fs, ⟨b, t, om⟩, v⟩
    exact ⟨⟨plan, fs, ⟨b.prepared, b.source, b.refines, b.properties, om, b.slots, b.steps, b.reads⟩, v⟩, t⟩
  · rintro ⟨⟨plan, fs, b, v⟩, t⟩
    exact ⟨plan, fs, ⟨⟨b.prepared, b.source, b.refines, b.properties, scopeOf_omitted _, b.slots, b.steps, b.reads⟩, t,
      b.omissions⟩, v⟩

/-- **Projection.** If properties hold, the older statement says that the model is safe. It keeps the settings that are
covered only here among its omissions. -/
theorem claim_below {g m scope ks ps rs pending asked cs hs}
    (h : Claim g m scope ks ps rs pending asked cs (.holds hs)) :
    ∃ scope', TemporalStatementV11.Claim g m scope' ks ps rs pending asked (.states .safe) ∧
      ∀ x, x ∈ scope.omitted → x ∈ scope'.omitted := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨_, ⟨plan, fs, d.below, safeR_of_safeQ v⟩, fun x hx => ?_⟩
  rw [d.omissions, retained, List.mem_filter] at hx
  rw [scopeOf_omitted, TemporalStatementV11.retained, List.mem_filter]
  exact ⟨hx.1, by rw [show Outcome.below (.holds hs) = .states .safe from rfl, TemporalStatementV11.covers_states]; rfl⟩

/-- **A property is decided here only within constraints, and the claim lists them.** So no such claim is one about the
model without them. -/
theorem claim_constrained {g m scope ks ps rs pending asked cs out plan fs}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) {k parts} (h : (k, .selected parts) ∈ cs) : ks ≠ [] := by
  have limited := (confined_unread d h).1
  rw [d.below.slots]
  exact fun none => limited (List.map_eq_nil_iff.mp none)

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' cs cs' out}
    (a : Claim g m scope ks ps rs pending asked cs out) (b : Claim g m scope' ks' ps' rs' pending' asked' cs' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ asked = asked' ∧ cs = cs' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.below.prepared.symm.trans e.below.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.below.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.below.refines
  cases all.symm.trans all'
  obtain ⟨_, _, has, rfl⟩ := d.below.properties
  obtain ⟨_, _, has', rfl⟩ := e.below.properties
  cases has.symm.trans has'
  obtain ⟨_, _, read, rfl⟩ := d.confined
  obtain ⟨_, _, read', rfl⟩ := e.confined
  cases read.symm.trans read'
  refine ⟨?_, d.below.slots.trans e.below.slots.symm, Except.ok.inj (d.below.steps.symm.trans e.below.steps), rfl, rfl,
    rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** A property that a claim says holds fails in no other claim, neither at the end of a trace. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' cs cs' hs k tr}
    (a : Claim g m scope ks ps rs pending asked cs (.holds hs)) (mem : k ∈ hs) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' cs' (.broken k tr) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveQ s mem v

/-- Nor on a behavior. -/
theorem claim_exclusive_loop {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' cs cs' hs k l}
    (a : Claim g m scope ks ps rs pending asked cs (.holds hs)) (mem : k ∈ hs) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' cs' (.refuted k l) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveQ_loop s mem v

/-- Nor has the model a failure of a state, a step or a refinement. -/
theorem claim_exclusive_states {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' cs cs' hs o}
    (a : Claim g m scope ks ps rs pending asked cs (.holds hs))
    (b : Claim g m scope' ks' ps' rs' pending' asked' cs' (.older (.states o))) : o = .safe := by
  obtain ⟨_, below, _⟩ := claim_below a
  exact RefineStatementV11.claim_exclusive (TemporalStatementV11.claim_states.mp below).1
    (TemporalStatementV11.claim_states.mp (claim_older.mp b).1).1

theorem judged_selected {g m scope ks ps rs pending asked cs out plan fs c j}
    (d : Describes g m scope ks ps rs pending asked cs out plan fs) (read : readQ g m = .ok c) (hj : j ∈ c.judged) :
    (j.at_, .selected (j.duties.map (·.matter))) ∈ cs := by
  obtain ⟨_, as, all, standings, _⟩ := readQ_parts read
  obtain ⟨_, as', all', rfl⟩ := d.confined
  cases all.symm.trans all'
  obtain ⟨_, _, _, _, each⟩ := attachedQ d.below.prepared read
  obtain ⟨q, _, mem, _, _, _, _, _, _, reads⟩ := each j hj
  rw [reads.place, ← standings]
  exact mem

/-- A claim that a property fails names one that is judged here. -/
theorem claim_broken {g m scope ks ps rs pending asked cs k tr}
    (h : Claim g m scope ks ps rs pending asked cs (.broken k tr)) : ∃ parts, (k, .selected parts) ∈ cs := by
  obtain ⟨_, _, d, c, bound, j, hj, rfl, _⟩ := h
  exact ⟨_, judged_selected d bound.1 hj⟩

theorem claim_refuted {g m scope ks ps rs pending asked cs k l}
    (h : Claim g m scope ks ps rs pending asked cs (.refuted k l)) : ∃ parts, (k, .selected parts) ∈ cs := by
  obtain ⟨_, _, d, c, bound, j, hj, rfl, _⟩ := h
  exact ⟨_, judged_selected d bound.1 hj⟩

/-- So does a claim that some hold, for each of them. -/
theorem claim_holds {g m scope ks ps rs pending asked cs hs}
    (h : Claim g m scope ks ps rs pending asked cs (.holds hs)) : ∀ k ∈ hs, ∃ parts, (k, .selected parts) ∈ cs := by
  obtain ⟨_, _, d, c, bound, _, holds⟩ := h
  intro k hk
  obtain ⟨j, hj, rfl, _⟩ := holds k hk
  exact ⟨_, judged_selected d bound.1 hj⟩

/-- **Full, and only within the constraints.** A claim with a new outcome that omits nothing has decided every property, left no
refinement open, and lists a constraint, if the model has a property at all. -/
theorem recover_full {g m ks ps rs pending asked cs out}
    (h : Claim g m .Full ks ps rs pending asked cs out) : (∀ a ∈ asked, out.decides a.1 = true) ∧ pending = [] := by
  obtain ⟨plan, fs, d, _⟩ := h
  constructor
  · intro a ha
    refine Decidable.byContradiction fun no => ?_
    have no := Bool.not_eq_true _ |>.mp no
    have := (properties_retained d ha).mpr ⟨a.1, mem_leaves.mpr ⟨⟨a.2, ha⟩, no⟩, rfl⟩
    simp [Scope.omitted] at this
  · refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    have older := TemporalStatementV11.describes_older d.below
    obtain ⟨r, hr, place⟩ := RefineStatementV11.pending_requested older q hq
    have := (RefineStatementV11.refines_retained older hr).mpr ⟨q, hq, by rw [place]⟩
    rw [scopeOf_omitted, ← others_retained d (by simp [settingFor]) (by simp [settingFor])] at this
    simp [Scope.omitted] at this

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request := TemporalStatementV11.pendingOf g m out.below

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT)) (confined : List (Occurrence × AskedQ))
    (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, answers g m, F0.V11.confined g m with
  | .ok (plan, fs), .ok xs, .ok (_, as), .ok (_, bs) =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (asked = as.map (·.brief)) &&
      decide (confined = bs.map (·.brief)) &&
      decide (scope.omitted =
        retained plan requests (RefineStatementV11.leaves out.below.older (xs.map (·.1))) asked out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _ => false

theorem claim {g m scope constraints steps requests asked confined coverage out}
    (d : describes g m scope constraints steps requests asked confined coverage out = true)
    (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests (pendingOf g m out) asked confined out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs f as x bs p all has read
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨⟨rs, ask⟩, cs⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = RefineStatementV11.leaves out.below.older (xs.map (·.1)) := by
        simp only [pendingOf, TemporalStatementV11.pendingOf, RefineStatementV11.pendingOf, all]
      exact ⟨plan, fs, ⟨⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, ⟨f, as, has, ask⟩, scopeOf_omitted _, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, ⟨x, bs, read, cs⟩, by rw [open_]; exact om⟩, cov ▸ v⟩
    · cases l
  · cases d

end ConfinedStatementV11
