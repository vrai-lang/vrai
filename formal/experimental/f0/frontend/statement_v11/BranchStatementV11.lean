import PastStatementV11
import V11Branch

/-!
# The v1.1 source statement with properties of branching time

Unsigned and experimental. `PastStatementV11.Claim` calls every property of branching time unsupported. The claim here is that
claim, with a list of the ones that `V11Branch` reads nevertheless, and with two more outcomes about them.

- `asked` and `timed` are unchanged. `branched` has the places of the properties that are judged here. Each of them is
  unsupported in `asked` and is not in `timed` (`branched_unread`), so no property has two meanings.
- An older outcome is exactly the older claim (`claim_older`). It decides none of these properties.
- Both new outcomes include that the model is safe, with the older claim that says so (`claim_below`). For most of these
  properties no single run shows that one fails, so the proof is about all reachable states in either case.
- That one fails leaves every other property open.
- `properties` stays an omission as long as one of its entries is open. `expect` always stays: it is not judged here, and
  no outcome is evidence for it or takes evidence from it.

This file and what it imports have the meaning of a claim. No checker of certificates is among them.
-/

namespace BranchStatementV11
open Surface F0.V11
open F0.Loading (Plan)
open SourceDraft (Setting Scope)
open SourceStatementV11 (slots)
open StepStatementV11 (uncovered Reads scopeOf scopeOf_omitted)
open RefineStatementV11 (settingFor Obligation.brief)
open TemporalStatementV11 (retained_other property_uncovered)

inductive Outcome where
  /-- What `PastStatementV11` says. Every property that is judged here stays open. -/
  | older (out : PastStatementV11.Outcome)
  /-- The model is safe, the properties `ks` and `ps` of the older statements hold, and so do the properties `bs` that are
  judged here. -/
  | holds (ks ps bs : List Occurrence)
  /-- The model is safe, and this property, which is judged here, fails. `e` shows it. -/
  | refuted (k : Occurrence) (e : Failing)

/-- Does the outcome decide the property at this place? -/
def Outcome.decides : Outcome → Occurrence → Bool
  | .older out, k => out.decides k
  | .holds ks ps bs, k => k ∈ ks || k ∈ ps || k ∈ bs
  | .refuted k _, k' => k' = k

/-- What the outcome says in the older statement. A model of which a property of branching time fails is safe. -/
def Outcome.below : Outcome → PastStatementV11.Outcome
  | .older out => out
  | .holds ks ps _ => .holds ks ps
  | .refuted _ _ => .holds [] []

/-- The properties that the outcome leaves open, in source order. -/
def leaves (out : Outcome) (asked : List (Occurrence × AskedT)) : List Occurrence :=
  (asked.map (·.1)).filter (!out.decides ·)

/-- What the outcome does not cover, by the rule of `TemporalStatementV11` for the properties that are open here. -/
def retained (p : Plan) (requests : List (Occurrence × Standing)) (pending : List Request)
    (asked : List (Occurrence × AskedT)) (out : Outcome) : List Setting :=
  (RefineStatementV11.retained p requests pending).filter (!TemporalStatementV11.covers asked (leaves out asked) pending ·)

/-- How a claim must describe the model that the source gives. All but `branched` and the scope is as in
`PastStatementV11`. -/
structure Describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (timed : List (Occurrence × Kind)) (branched : List Occurrence) (out : Outcome) (plan : Plan)
    (filters : List Filter) : Prop where
  below : PastStatementV11.Describes g m
    (scopeOf (PastStatementV11.retained plan requests pending asked out.below)) constraints steps requests pending
    asked timed out.below plan filters
  branched : ∃ js, F0.V11.branched g m = .ok js ∧ branched = js.map (·.at_)
  omissions : scope.omitted = retained plan requests pending asked out

def Verdict (g : Graph) (m : String) (scope : F0.Canonical.Coverage) : Outcome → Prop
  | .older out => PastStatementV11.Verdict g m scope out
  | .holds ks ps bs => SafeW g m scope ks ps bs
  | .refuted k e => ViolationW g m scope k e

def Claim (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (pending : List Request) (asked : List (Occurrence × AskedT))
    (timed : List (Occurrence × Kind)) (branched : List Occurrence) (out : Outcome) : Prop :=
  ∃ plan filters, Describes g m scope constraints steps requests pending asked timed branched out plan filters ∧
    Verdict g m (coverageOf plan) out

/-! ## Every property is accounted for -/

theorem mem_leaves {out asked k} : k ∈ leaves out asked ↔ (∃ a, (k, a) ∈ asked) ∧ out.decides k = false := by
  simp [leaves]

/-- **`properties` is an omission exactly as long as one of its entries is open.** -/
theorem properties_retained {g m scope ks ps rs pending asked ts bs out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) {a} (ha : a ∈ asked) :
    ("properties", a.1.position) ∈ scope.omitted ↔ ∃ k ∈ leaves out asked, k.position = a.1.position := by
  rw [d.omissions, retained, List.mem_filter]
  have older := retained_other (rs := rs) (pending := pending) (property_uncovered d.below.below a ha) (by simp)
  have here : asked.any (·.1.position == a.1.position) = true := List.any_eq_true.mpr ⟨a, ha, by simp⟩
  simp only [older, true_and, TemporalStatementV11.covers, here]
  simp

/-- **`fairness` is one as long as a property or a refinement is open**, and if there is no property. -/
theorem fairness_retained {g m scope ks ps rs pending asked ts bs out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) (set : ("fairness", i) ∈ uncovered plan) :
    ("fairness", i) ∈ scope.omitted ↔ asked = [] ∨ leaves out asked ≠ [] ∨ pending ≠ [] := by
  rw [d.omissions, retained, List.mem_filter]
  simp only [retained_other (rs := rs) (pending := pending) set (by simp), true_and, TemporalStatementV11.covers]
  cases asked <;> cases pending <;> cases h : leaves out _ <;> simp_all [leaves]

/-- **Every other setting stays**, as in the older claims. -/
theorem others_retained {g m scope ks ps rs pending asked ts bs out plan fs} {x : Setting}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) (p : x.1 ≠ "properties") (f : x.1 ≠ "fairness") :
    x ∈ scope.omitted ↔ x ∈ RefineStatementV11.retained plan rs pending := by
  rw [d.omissions, retained, List.mem_filter]
  simp [TemporalStatementV11.covers, p, f]

/-- **`expect` is never covered**, whatever the outcome is. -/
theorem expect_retained {g m scope ks ps rs pending asked ts bs out plan fs i}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) (set : ("expect", i) ∈ uncovered plan) :
    ("expect", i) ∈ scope.omitted :=
  (others_retained d (by simp) (by simp)).mpr (retained_other set (by simp))

/-- **What is judged here had no meaning before.** Each such property is one of the source that the older readers both
leave open. -/
theorem branched_unread {g m scope ks ps rs pending asked ts bs out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) :
    ∀ k ∈ bs, (∃ a, (k, a) ∈ asked ∧ a.unread = true) ∧ ∀ t ∈ ts, t.1 ≠ k := by
  obtain ⟨js, read, rfl⟩ := d.branched
  obtain ⟨past, old, rfl⟩ := d.below.timed
  obtain ⟨f, as, all, rfl⟩ := d.below.below.properties
  intro k hk
  obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hk
  obtain ⟨a, ha, open_, new, _, _, _, _, _, runs⟩ := (branched_reads d.below.below.prepared all old read).2 j hj
  refine ⟨⟨a.asked, List.mem_map.mpr ⟨a, ha, by simp [Answer.brief, runs.place]⟩, open_⟩, fun t ht => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  exact runs.place ▸ new i hi

/-- No two of them have the same place, so an outcome names one of them. -/
theorem branched_nodup {g m scope ks ps rs pending asked ts bs out plan fs}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) : bs.Nodup := by
  obtain ⟨js, read, rfl⟩ := d.branched
  exact branched_distinct read

/-! ## The older statement -/

/-- **Preservation.** An older outcome is the older claim, with the same scope, and leaves open every property that is
judged here. So nothing that was proved before is lost, changed or promoted. -/
theorem claim_older {g m scope ks ps rs pending asked ts bs o} :
    Claim g m scope ks ps rs pending asked ts bs (.older o) ↔
      PastStatementV11.Claim g m scope ks ps rs pending asked ts o ∧
        ∃ js, F0.V11.branched g m = .ok js ∧ bs = js.map (·.at_) := by
  constructor
  · rintro ⟨plan, fs, ⟨b, t, om⟩, v⟩
    exact ⟨⟨plan, fs, ⟨b.below, b.timed, om⟩, v⟩, t⟩
  · rintro ⟨⟨plan, fs, b, v⟩, t⟩
    exact ⟨plan, fs, ⟨⟨b.below, b.timed, scopeOf_omitted _⟩, t, b.omissions⟩, v⟩

/-- An outcome decides whatever it says in the older statement. -/
theorem decides_below {out : Outcome} {k} (h : out.below.decides k = true) : out.decides k = true := by
  cases out with
  | older => exact h
  | holds ks ps bs =>
    simp only [Outcome.below, PastStatementV11.Outcome.decides] at h
    simp only [Outcome.decides, h, Bool.true_or]
  | refuted => simp [Outcome.below, PastStatementV11.Outcome.decides] at h

/-- **Projection.** Every claim gives an older one: that the model is safe and that the older properties hold, or the older
outcome itself. It keeps the settings that are covered only here among its omissions. -/
theorem claim_below {g m scope ks ps rs pending asked ts bs out}
    (h : Claim g m scope ks ps rs pending asked ts bs out) :
    ∃ scope', PastStatementV11.Claim g m scope' ks ps rs pending asked ts out.below ∧
      ∀ x, x ∈ scope.omitted → x ∈ scope'.omitted := by
  obtain ⟨plan, fs, d, v⟩ := h
  refine ⟨_, ⟨plan, fs, d.below, ?_⟩, fun x hx => ?_⟩
  · cases out with
    | older => exact v
    | holds => exact safeP_of_safeW v
    | refuted => exact safeP_of_violationW v
  rw [d.omissions, retained, List.mem_filter] at hx
  rw [scopeOf_omitted, PastStatementV11.retained, List.mem_filter]
  refine ⟨hx.1, ?_⟩
  have fewer : ∀ k ∈ leaves out asked, k ∈ PastStatementV11.leaves out.below asked := by
    intro k hk
    obtain ⟨mem, no⟩ := mem_leaves.mp hk
    exact PastStatementV11.mem_leaves.mpr ⟨mem, Bool.eq_false_iff.mpr fun yes => by simp [decides_below yes] at no⟩
  have no := hx.2
  simp only [Bool.not_eq_true', TemporalStatementV11.covers, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.not_eq_false',
    List.any_eq_true] at no ⊢
  refine ⟨no.1.imp id fun ⟨k, hk, e⟩ => ⟨k, fewer k hk, e⟩, ?_⟩
  rcases no.2 with (a | a) | a
  · exact .inl (.inl a)
  · refine .inl (.inr ?_)
    cases h : leaves out asked with
    | nil => simp [h] at a
    | cons k rest =>
      have some_ := fewer k (by rw [h]; exact List.mem_cons_self)
      refine Bool.eq_false_iff.mpr fun e => ?_
      rw [List.isEmpty_iff.mp e] at some_
      cases some_
  · exact .inr a

/-! ## What the claims say of each other -/

/-- The scope and every list are functions of the source and the outcome. -/
theorem claim_fixed {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' bs bs' out}
    (a : Claim g m scope ks ps rs pending asked ts bs out) (b : Claim g m scope' ks' ps' rs' pending' asked' ts' bs' out) :
    scope = scope' ∧ ks = ks' ∧ ps = ps' ∧ rs = rs' ∧ pending = pending' ∧ asked = asked' ∧ ts = ts' ∧ bs = bs' := by
  obtain ⟨p, fs, d, _⟩ := a
  obtain ⟨q, gs, e, _⟩ := b
  cases d.below.below.prepared.symm.trans e.below.below.prepared
  obtain ⟨xs, all, rfl, rfl⟩ := d.below.below.refines
  obtain ⟨ys, all', rfl, rfl⟩ := e.below.below.refines
  cases all.symm.trans all'
  obtain ⟨_, _, has, rfl⟩ := d.below.below.properties
  obtain ⟨_, _, has', rfl⟩ := e.below.below.properties
  cases has.symm.trans has'
  obtain ⟨_, read, rfl⟩ := d.below.timed
  obtain ⟨_, read', rfl⟩ := e.below.timed
  cases read.symm.trans read'
  obtain ⟨_, more, rfl⟩ := d.branched
  obtain ⟨_, more', rfl⟩ := e.branched
  cases more.symm.trans more'
  refine ⟨?_, d.below.below.slots.trans e.below.below.slots.symm,
    Except.ok.inj (d.below.below.steps.symm.trans e.below.below.steps), rfl, rfl, rfl, rfl, rfl⟩
  have same := d.omissions.trans e.omissions.symm
  cases scope <;> cases scope' <;> simp_all [Scope.omitted]

/-- **Never both.** A property that a claim says holds fails in no other claim, under any description. -/
theorem claim_exclusive {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' bs bs' hs ls ns k e}
    (a : Claim g m scope ks ps rs pending asked ts bs (.holds hs ls ns)) (mem : k ∈ ns) :
    ¬ Claim g m scope' ks' ps' rs' pending' asked' ts' bs' (.refuted k e) := by
  obtain ⟨_, _, _, s⟩ := a
  rintro ⟨_, _, _, v⟩
  exact exclusiveW s mem v

/-- Nor has the model a failure of a state, a step or a refinement, also if a property is refuted here. -/
theorem claim_exclusive_states {g m scope scope' ks ks' ps ps' rs rs' pending pending' asked asked' ts ts' bs bs' out o hs ls}
    (a : Claim g m scope ks ps rs pending asked ts bs out) (safe : out.below = .holds hs ls)
    (b : Claim g m scope' ks' ps' rs' pending' asked' ts' bs' (.older (.older (.states o)))) : o = .safe := by
  obtain ⟨_, below, _⟩ := claim_below a
  exact PastStatementV11.claim_exclusive_states (safe ▸ below) (claim_older.mp b).1

theorem judged_branched {g m scope ks ps rs pending asked ts bs out plan fs c j}
    (d : Describes g m scope ks ps rs pending asked ts bs out plan fs) (read : readW g m = .ok c) (hj : j ∈ c.judged) :
    j.at_ ∈ bs := by
  obtain ⟨js, all, rfl⟩ := d.branched
  cases all.symm.trans (readW_parts read).2
  exact List.mem_map.mpr ⟨j, hj, rfl⟩

/-- A claim that a property fails names one that is judged here. -/
theorem claim_refuted {g m scope ks ps rs pending asked ts bs k e}
    (h : Claim g m scope ks ps rs pending asked ts bs (.refuted k e)) : k ∈ bs := by
  obtain ⟨_, _, d, c, bound, _, j, hj, rfl, _⟩ := h
  exact judged_branched d bound.1 hj

/-- So does a claim that some hold, for each of them. -/
theorem claim_holds {g m scope ks ps rs pending asked ts bs hs ls ns}
    (h : Claim g m scope ks ps rs pending asked ts bs (.holds hs ls ns)) : ∀ k ∈ ns, k ∈ bs := by
  obtain ⟨_, _, d, c, bound, _, holds⟩ := h
  intro k hk
  obtain ⟨j, hj, rfl, _⟩ := holds k hk
  exact judged_branched d bound.1 hj

/-- A property that fails leaves open every other one. -/
theorem open_refuted {asked : List (Occurrence × AskedT)} {k e} :
    ∀ a ∈ asked, a.1 ≠ k → a.1 ∈ leaves (.refuted k e) asked :=
  fun a ha no => mem_leaves.mpr ⟨⟨a.2, ha⟩, by simpa [Outcome.decides] using no⟩

/-- **Full.** A claim that omits nothing has decided every property and left no refinement open. -/
theorem recover_full {g m ks ps rs pending asked ts bs out}
    (h : Claim g m .Full ks ps rs pending asked ts bs out) : (∀ a ∈ asked, out.decides a.1 = true) ∧ pending = [] := by
  obtain ⟨plan, fs, d, _⟩ := h
  constructor
  · intro a ha
    refine Decidable.byContradiction fun no => ?_
    have no := Bool.not_eq_true _ |>.mp no
    have := (properties_retained d ha).mpr ⟨a.1, mem_leaves.mpr ⟨⟨a.2, ha⟩, no⟩, rfl⟩
    simp [Scope.omitted] at this
  · refine List.eq_nil_iff_forall_not_mem.mpr fun q hq => ?_
    have older := TemporalStatementV11.describes_older d.below.below
    obtain ⟨r, hr, place⟩ := RefineStatementV11.pending_requested older q hq
    have := (RefineStatementV11.refines_retained older hr).mpr ⟨q, hq, by rw [place]⟩
    rw [scopeOf_omitted, ← others_retained d (by simp [settingFor]) (by simp [settingFor])] at this
    simp [Scope.omitted] at this

/-! ## Claims from proofs -/

/-- The refinements that a claim leaves open. -/
def pendingOf (g : Graph) (m : String) (out : Outcome) : List Request := PastStatementV11.pendingOf g m out.below

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (g : Graph) (m : String) (scope : Scope) (constraints : List Setting) (steps : Option Listing)
    (requests : List (Occurrence × Standing)) (asked : List (Occurrence × AskedT)) (timed : List (Occurrence × Kind))
    (branched : List Occurrence) (coverage : F0.Canonical.Coverage) (out : Outcome) : Bool :=
  match prepare g m, placed g m .finite, answers g m, timely g m, F0.V11.branched g m with
  | .ok (plan, fs), .ok xs, .ok (_, as), .ok ts, .ok js =>
    decide (requests = xs.map (Obligation.brief ·.1)) && decide (asked = as.map (·.brief)) &&
      decide (timed = ts.map (·.brief)) && decide (branched = js.map (·.at_)) &&
      decide (scope.omitted =
        retained plan requests (RefineStatementV11.leaves out.below.below.older (xs.map (·.1))) asked out) &&
      decide (constraints = slots fs) && decide (coverageOf plan = coverage) &&
      match listing plan m with | .ok l => decide (l = steps) | .error _ => false
  | _, _, _, _, _ => false

theorem claim {g m scope constraints steps requests asked timed branched coverage out}
    (d : describes g m scope constraints steps requests asked timed branched coverage out = true)
    (v : Verdict g m coverage out) :
    Claim g m scope constraints steps requests (pendingOf g m out) asked timed branched out := by
  unfold describes at d
  split at d
  · rename_i plan fs xs f as ts js p all has old read
    simp only [Bool.and_eq_true, decide_eq_true_eq] at d
    obtain ⟨⟨⟨⟨⟨⟨⟨rs, ask⟩, time⟩, new⟩, om⟩, ks⟩, cov⟩, l⟩ := d
    split at l
    · rename_i l' e
      have open_ : pendingOf g m out = RefineStatementV11.leaves out.below.below.older (xs.map (·.1)) := by
        simp only [pendingOf, PastStatementV11.pendingOf, TemporalStatementV11.pendingOf, RefineStatementV11.pendingOf, all]
      exact ⟨plan, fs, ⟨⟨⟨p, prepare_source p, ⟨xs, all, rs, open_⟩, ⟨f, as, has, ask⟩, scopeOf_omitted _, ks,
        of_decide_eq_true l ▸ e, StepStatementV11.prepare_reads p⟩, ⟨ts, old, time⟩, scopeOf_omitted _⟩, ⟨js, read, new⟩,
        by rw [open_]; exact om⟩, cov ▸ v⟩
    · cases l
  · cases d

end BranchStatementV11
