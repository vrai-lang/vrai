import RefineStatementV11
import V11Assume

/-!
# The v1.1 source statement for models without states

Unsigned and experimental. A model that has assumptions and no `spec`, `init` or `next` has no states, and no
claim of `SourceStatementV11`, `StepStatementV11` or `RefineStatementV11` is about it. None of them changes. A claim
here is about the list of assumptions and nothing else. It has no scope, no trace and no safety, so it is never
`Full`, and it is no claim of the other statements in disguise (`claim_no_states`).

An outcome is what the assumptions mean by `evalU`, where a range and `maps` have all their elements. What the
evaluator finds under its budgets is always that (`AssumeA.meant`), and where it stops at a budget a claim needs a
proof that the evaluator does not give.

Parsing and type checking of the source text are not part of a claim.
-/

namespace AssumeStatementV11
open Surface F0.V11
open SourceDraft (Setting)

/-- `assumptionsChecked`, `assumptionFalse i` or `assumptionFault i`, where `i` is a place in the list, from 0. -/
abbrev Outcome := AssumeOutcome

/-- What a claim lists of an assumption: the position of the setting with the place in its list, and the name of
the function. -/
def entry (a : Assumption) : Occurrence × String := (a.at_, a.name)

/-- What the source sets that no outcome covers. That is `expect`, which says what a test suite expects. -/
def uncovered (c : AssumeContext) : List Setting := (c.expect.map (("expect", ·))).toList

/-- How a claim must describe the model that the source gives. -/
structure Describes (g : Graph) (m : String) (assumptions : List (Occurrence × String)) (omitted : List Setting)
    (c : AssumeContext) : Prop where
  read : readA g m = .ok c
  assumptions : assumptions = c.assumptions.map entry
  omissions : omitted = uncovered c

def Claim (g : Graph) (m : String) (assumptions : List (Occurrence × String)) (omitted : List Setting)
    (out : Outcome) : Prop :=
  ∃ c, Describes g m assumptions omitted c ∧ c.GivesU out

/-! ## What a claim says of its source -/

/-- The lists and the outcome are functions of the source. No claim can choose them, and no model has two
outcomes. -/
theorem claim_fixed {g m as bs xs ys out out'} (a : Claim g m as xs out) (b : Claim g m bs ys out') :
    as = bs ∧ xs = ys ∧ out = out' := by
  obtain ⟨c, d, h⟩ := a
  obtain ⟨c', d', h'⟩ := b
  cases Except.ok.inj (d.read.symm.trans d'.read)
  exact ⟨d.assumptions.trans d'.assumptions.symm, d.omissions.trans d'.omissions.symm, GivesBy.unique h h'⟩

/-- **The list of a claim is that of the source**: every entry, in its order, at the places 0, 1, 2 and so on of
the one setting. Each is run by the body that its own declaration compiles to. -/
theorem claim_source {g m as xs out} (h : Claim g m as xs out) : ∃ c q env, Describes g m as xs c ∧
    ReadsA g m c q env ∧ as.map (·.2) = q.names ∧
    as.map (·.1) = (List.range q.names.length).map (⟨q.position, ·⟩) ∧
    ∀ a ∈ c.assumptions, functionNamed env "" a.name = .ok a.pred ∧
      ∃ f b, nth env.funcs a.pred = some f ∧ compileFn env f = .ok b ∧ nth c.prog.funcs a.pred = some b := by
  obtain ⟨c, d, _⟩ := h
  obtain ⟨q, env, r, names, places, all⟩ := attachedA d.read
  refine ⟨c, q, env, d, r, ?_, ?_, all⟩
  · rw [d.assumptions, List.map_map, ← names]
    rfl
  · rw [d.assumptions, List.map_map, ← places]
    rfl

/-- No two entries have the same occurrence, also when they name the same function. -/
theorem claim_distinct {g m as xs out} (h : Claim g m as xs out) : (as.map (·.1)).Nodup := by
  obtain ⟨c, d, _⟩ := h
  rw [d.assumptions, List.map_map]
  exact readA_distinct d.read

/-- An empty list has no claim. -/
theorem claim_some {g m as xs out} (h : Claim g m as xs out) : as ≠ [] := by
  obtain ⟨c, d, _⟩ := h
  rw [d.assumptions]
  simpa using readA_some d.read

/-- The index of a failure is one of the list. -/
theorem claim_index {g m as xs i} (h : Claim g m as xs (.assumptionFalse i) ∨ Claim g m as xs (.assumptionFault i)) :
    ∃ x, as[i]? = some x := by
  have inside : ∀ {c v}, Describes g m as xs c → c.AtU i v → ∃ x, as[i]? = some x := by
    rintro c v d ⟨a, here, _⟩
    exact ⟨entry a, by rw [d.assumptions, List.getElem?_map, here]; rfl⟩
  rcases h with ⟨_, d, _, at_⟩ | ⟨_, d, _, at_⟩
  · exact inside d at_
  · exact inside d at_

/-- What a claim lists as uncovered is `expect` or nothing. Any other setting refuses the model. -/
theorem claim_uncovered {g m as xs out} (h : Claim g m as xs out) : ∀ x ∈ xs, x.1 = "expect" := by
  obtain ⟨c, d, _⟩ := h
  rw [d.omissions]
  cases e : c.expect <;> simp [uncovered, e]

/-! ## The other statements -/

/-- **No model has a claim here and a claim about states**, whatever the scope, the route and the outcome. -/
theorem claim_no_states {g m as xs out} (h : Claim g m as xs out) :
    (∀ scope ks pending o, ¬ SourceStatementV11.Claim g m scope ks pending o) ∧
    (∀ scope ks ps pending o, ¬ StepStatementV11.Claim g m scope ks ps pending o) ∧
    ∀ route scope ks ps rs pending o, ¬ RefineStatementV11.Claim g m route scope ks ps rs pending o := by
  obtain ⟨c, d, gives⟩ := h
  obtain ⟨safeC, badC, safeS, badS, safeR, badR⟩ := assumeU_stateless ⟨c, d.read, gives⟩
  refine ⟨?_, ?_, ?_⟩
  · rintro scope ks pending o ⟨_, _, _, v⟩
    cases o with
    | safe => exact safeC _ v
    | violation => exact badC _ _ _ v
  · rintro scope ks ps pending o ⟨_, _, _, v⟩
    cases o with
    | safe => exact safeS _ v
    | violation => exact badC _ _ _ v
    | stepViolation => exact badS _ _ _ v
  · rintro route scope ks ps rs pending o ⟨_, _, _, v⟩
    cases o with
    | safe => exact safeR _ _ v
    | violation => exact badC _ _ _ v
    | stepViolation => exact badS _ _ _ v
    | refinementViolation => exact badR _ _ _ _ v

/-- A claim is a result of `V11Assume`, and each result has exactly one claim. -/
theorem claim_iff {g m out} : AssumeU g m out ↔ ∃ as xs, Claim g m as xs out := by
  constructor
  · rintro ⟨c, read, gives⟩
    exact ⟨_, _, c, ⟨read, rfl, rfl⟩, gives⟩
  · rintro ⟨_, _, c, d, gives⟩
    exact ⟨c, d.read, gives⟩

/-- **What the evaluator finds is what a claim says.** So no proof of a claim can go against it. -/
theorem claim_evaluated {g m as xs out out'} (h : Claim g m as xs out) (k : AssumeA g m out') : out = out' := by
  exact assumeU_unique (claim_iff.mpr ⟨as, xs, h⟩) k.meant

/-! ## Claims from proofs -/

/-- What the source must be asked before a proof is a claim. The kernel evaluates it. -/
def describes (c : AssumeContext) (assumptions : List (Occurrence × String)) (omitted : List Setting) : Bool :=
  decide (assumptions = c.assumptions.map entry) && decide (omitted = uncovered c)

theorem claimU {g m as xs c out} (read : readA g m = .ok c) (d : describes c as xs = true) (h : AssumeU g m out) :
    Claim g m as xs out := by
  simp only [describes, Bool.and_eq_true, decide_eq_true_eq] at d
  obtain ⟨c', read', gives⟩ := h
  cases Except.ok.inj (read.symm.trans read')
  exact ⟨c, ⟨read, d.1, d.2⟩, gives⟩

/-- The same from what the evaluator finds. -/
theorem claim {g m as xs c out} (read : readA g m = .ok c) (d : describes c as xs = true) (h : AssumeA g m out) :
    Claim g m as xs out := claimU read d h.meant

end AssumeStatementV11
