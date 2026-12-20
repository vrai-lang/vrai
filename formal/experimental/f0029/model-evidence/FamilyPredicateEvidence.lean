import FamilyActionEvidence

/-! Occurrences are indexed in the original request lists. Optional
readings distinguish an absent occurrence from a present evaluation fault. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def emittedInvs (n : Nat) := emitPreds n checked.proof.invs
def emittedAssumptions (n : Nat) := emitClosed n checked.proof.assumptions

def predicateAt (ρ : ValEnv) (es : List Expr) (i : Nat) :=
  es[i]?.map (evalM machineCfg .empty ρ)

structure PredicateAgreement (s : Source g name) (invs assumptions : List Expr)
    (deadlock : Bool) : Prop where
  typed : ∀ e ∈ invs, HasTypeM .empty (Model.selfTy s.plan.state.core) e .bool
  closed : ∀ e ∈ assumptions, HasTypeM .empty (fun _ => none) e .bool
  policy : deadlock = s.frame.header.deadlock
  observations : ∀ v, invs.map (evalM machineCfg .empty (Model.env v)) = s.observations v
  premises : assumptions.map (evalM machineCfg .empty (fun _ => none)) = s.assumptions
  generated : ∀ e, s.plan.generated = some e → ∀ v,
    predicateAt (Model.env v) invs 0 = some (e.eval s.size (Source.bind v))
  requested : ∀ i v,
    invs[s.index i]?.isSome = s.frame.header.invs[i]?.isSome ∧
    predicateAt (Model.env v) invs (s.index i) =
      (s.frame.header.invs[i]?.bind s.plan.lookup).map (fun e => e.eval s.size (Source.bind v))
  assumptionAt : ∀ i,
    assumptions[i]?.isSome = s.frame.header.assumptions.refs[i]?.isSome ∧
    predicateAt (fun _ => none) assumptions i =
      (s.frame.header.assumptions.refs[i]?.bind s.plan.lookupClosed).map
        (fun e => e.eval s.size (fun _ => none))

private theorem equalLength {xs : List α} {ys : List β}
    (h : ∀ i : Nat, xs[i]?.isSome = ys[i]?.isSome) : xs.length = ys.length := by
  have a := h xs.length
  have b := h ys.length
  simp at a b
  omega

theorem PredicateAgreement.counts {s : Source g name} {policy : Bool}
    (h : PredicateAgreement s invs assumptions policy) :
    invs.length = s.plan.generated.toList.length + s.frame.header.invs.length ∧
    assumptions.length = s.frame.header.assumptions.refs.length := by
  have refs : s.invs.length = s.frame.header.invs.length :=
    equalLength fun i => (Program.position s.origins i).2
  exact ⟨by simpa [Source.observations,Source.checks,refs] using
    congrArg List.length (h.observations (.bool false)),
    equalLength fun i => (h.assumptionAt i).1⟩

theorem predicateAgreement (c : Checked g name) :
    PredicateAgreement c.source c.model.invs c.model.assumes c.model.deadlock :=
  ⟨c.typed.invs,c.typed.assumes,rfl,c.observations,c.assumptions,
    fun _ h => c.generated h,c.request,c.assumptionAt⟩

theorem evidencePredicates (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    c.source.frame.header.invs = checked.source.frame.header.invs ∧
    c.source.frame.header.assumptions = checked.source.frame.header.assumptions ∧
    (∀ i, c.source.index i = checked.source.plan.generated.toList.length + i) ∧
    c.model.invs = emittedInvs n ∧ c.model.assumes = emittedAssumptions n ∧
    c.model.deadlock = checked.source.frame.header.deadlock ∧
    PredicateAgreement c.source (emittedInvs n) (emittedAssumptions n)
      checked.source.frame.header.deadlock := by
  let c := instanceAtSize n pos
  have goals : c.model.invs = emittedInvs n := by
    change emitPreds (instanceAtSize n pos).source.size checked.proof.invs = _
    rw [instanceSize]
    rfl
  have closed : c.model.assumes = emittedAssumptions n := by
    change emitClosed (instanceAtSize n pos).source.size checked.proof.assumptions = _
    rw [instanceSize]
    rfl
  refine ⟨rfl,rfl,fun _ => rfl,goals,closed,rfl,?_⟩
  rw [← goals,← closed]
  exact predicateAgreement c

-- Exact remains the original receipt contract. Predicate preservation
-- alone does not discharge any assumption or turn it into a certificate.
theorem receiptBoundary (n : Nat) (pos : 0 < n) :
    Exact (instanceAtSize n pos) ↔ checked.source.frame.header.assumptions = .absent :=
  ⟨fun h => h.unconditional,fun empty => exactAt n pos empty⟩

private def reading : EvalRes → String
  | .ok (.bool b) => toString b
  | .ok _ => "non-boolean"
  | .err => "fault"

-- Measure emitted readings at the actual anchor, including false premises.
#eval show List String × List (List String) × Bool from
  let m := checked.model
  (m.assumes.map fun e => reading (m.ev (fun _ => none) e),
   (m.evA (fun _ => none) m.init).1.map fun v =>
     m.invs.map fun e => reading (m.ev (Model.env v) e),
   m.deadlock)

#print axioms receiptBoundary
run_cmd audit ``receiptBoundary
#print axioms PredicateAgreement.counts
run_cmd audit ``PredicateAgreement.counts
#print axioms predicateAgreement
#print axioms evidencePredicates
run_cmd audit ``predicateAgreement
run_cmd audit ``evidencePredicates
end F0029.Induction.Run
