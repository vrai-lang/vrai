import FamilyStartEvidence
import FamilyPredicateEvidence

/-! A complete safety model emitted from one selected derivation.
The result transports safety in either direction, including for models
whose initializers or predicates fault. It supplies no safety premise. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def emittedModel (n : Nat) : Model where
  cfg := machineCfg
  init := emittedInit n
  next := emittedNext n
  invs := emittedInvs n
  assumes := emittedAssumptions n
  deadlock := checked.source.frame.header.deadlock

/-- Exact identity includes the evaluator configuration and all defaults.
The other fields expose the semantics needed by a consumer or a control. -/
structure ModelAgreement (c : Checked g name) (m : Model) : Prop where
  identity : m = c.model
  typed : m.Typed c.source.plan.state.core
  initial : InitialAgreement c.source m.init
  successors : ∀ v, m.evA (Model.env v) m.next = c.source.successors v
  predicates : PredicateAgreement c.source m.invs m.assumes m.deadlock
  safety : Safe m ↔ c.source.safe

/-- Connect the independently emitted pieces to the checked model, without
supplying any expected action, expression or state. -/
theorem evidenceModel (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    produce (graphAt n) raw.2 = some c ∧
    c.source.size = n ∧ c.source.frame.header = frame (labels n) ∧
    c.source.plan = checked.source.plan ∧ ModelAgreement c (emittedModel n) := by
  let c := instanceAtSize n pos
  obtain ⟨_,initEq,starts⟩ := evidenceInitial n pos
  obtain ⟨accepted,nextEq,_,steps⟩ := evidenceStep n pos
  obtain ⟨_,_,_,invsEq,assumesEq,policyEq,readings⟩ := evidencePredicates n pos
  have same : emittedModel n = c.model := by
    unfold emittedModel
    rw [← initEq,← nextEq,← invsEq,← assumesEq,← policyEq]
    rfl
  refine ⟨accepted,instanceSize n pos,rfl,rfl,same,?_,starts,steps,readings,?_⟩
  · rw [same]
    exact c.typed
  · rw [same]
    exact c.safe_iff

/-- Specialize the same theorem to the graph and model name received
from the exporter, with every original request and source span intact. -/
theorem evidenceModelAnchor :
    ∃ c : Checked raw.1 raw.2, produce raw.1 raw.2 = some c ∧
      c.source.size = header.labels.length ∧
      c.source.frame.header = checked.source.frame.header ∧
      ModelAgreement c (emittedModel header.labels.length) := by
  obtain ⟨_,anchor,pos⟩ := evidenceAnchor
  obtain ⟨accepted,size,selected,_,agreement⟩ := evidenceModel _ pos
  rw [← anchor]
  refine ⟨_,accepted,size,selected.trans ?_,agreement⟩
  kernel_rfl

-- Observe the emitted model at the anchor. The counts include duplicates.
#eval show String × Nat × Nat × Nat × Bool × List (Nat × Bool) from
  let n := header.labels.length
  let m := emittedModel n
  let outcomes := m.evA (fun _ => none) m.init
  (raw.2,n,m.assumes.length,m.invs.length,m.deadlock,
    outcomes.1.map fun v =>
      let successors := m.evA (Model.env v) m.next
      (successors.1.length,successors.2))

#print axioms evidenceModelAnchor
run_cmd audit ``evidenceModelAnchor
#print axioms evidenceModel
run_cmd audit ``evidenceModel
end F0029.Induction.Run
