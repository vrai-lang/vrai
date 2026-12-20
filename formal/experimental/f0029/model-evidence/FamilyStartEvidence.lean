import FamilyActionEvidence

/-! Exact initialization at arbitrary size. A blocked or faulty initializer
still has semantics. Readiness is a separate property. -/
namespace F0029.Induction.Run
open Machine TypedTLA Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

def emittedInit (n : Nat) := checked.proof.init.emit n

def startOutcomes (a : Action) := evalActionM machineCfg (fun _ => none) a

structure InitialAgreement (s : Source g name) (a : Action) : Prop where
  typed : HasActionTypeM .empty (fun _ => none) a s.plan.state.core
  outcomes : startOutcomes a = s.initial

namespace InitialAgreement
variable {s : Source g name} {a : Action}

theorem occurrence (h : InitialAgreement s a) (i : Nat) :
    (startOutcomes a).1[i]? = s.initial.1[i]? := by rw [h.outcomes]

theorem fault (h : InitialAgreement s a) : (startOutcomes a).2 = s.initial.2 := by
  rw [h.outcomes]

theorem nonempty (h : InitialAgreement s a) :
    (startOutcomes a).1 ≠ [] ↔ ∃ v, s.starts v := by
  rw [h.outcomes]
  constructor
  · exact List.exists_mem_of_ne_nil _
  · rintro ⟨v,hv⟩ empty
    unfold Source.starts at hv
    rw [empty] at hv
    exact List.not_mem_nil hv

end InitialAgreement

theorem evidenceInitial (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    c.source.frame.header.init = checked.source.frame.header.init ∧
    c.model.init = emittedInit n ∧ InitialAgreement c.source (emittedInit n) := by
  let c := instanceAtSize n pos
  have same : c.model.init = emittedInit n := by
    change checked.proof.init.emit (instanceAtSize n pos).source.size = _
    rw [instanceSize]
    rfl
  refine ⟨rfl,same,?_⟩
  rw [← same]
  exact ⟨c.typed.init,c.initial⟩

-- Development and holdout measurements use observable data from the
-- original anchor. No expected state is supplied to the proof.
#eval show Nat × Nat × Bool from
  let r := startOutcomes (emittedInit header.labels.length)
  (r.1.length,r.1.eraseDups.length,r.2)

#print axioms evidenceInitial
#print axioms InitialAgreement.occurrence
#print axioms InitialAgreement.fault
#print axioms InitialAgreement.nonempty
run_cmd audit ``evidenceInitial
run_cmd audit ``InitialAgreement.occurrence
run_cmd audit ``InitialAgreement.fault
run_cmd audit ``InitialAgreement.nonempty
end F0029.Induction.Run
