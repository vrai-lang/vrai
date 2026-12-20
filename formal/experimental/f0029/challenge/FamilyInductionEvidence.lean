import ParametricStep
import FamilyModelEvidence

/-! Join the two derivations at the output of the same structural checker.
The only specialization is the input selected by the installed driver. -/
namespace F0029.Induction.Run
open Machine Pipeline

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

structure StructuralSafety (c : Checked g name) (n : Nat) : Prop where
  size : c.source.size = n
  result : Result c
  agreement : ModelAgreement c (emittedModel n)
  safe : Safe (emittedModel n)

private theorem joinSafety {c d : Checked g name} {n : Nat}
    (accepted : produce g name = some c) (size : c.source.size = n)
    (agreement : ModelAgreement c (emittedModel n)) (proof : Result d) :
    StructuralSafety c n := by
  have same := Option.some.inj (proof.checked.symm.trans accepted)
  subst d
  exact ⟨size,proof,agreement,agreement.safety.mpr proof.source⟩

theorem structuralEverySize (n : Nat) (pos : 0 < n) :
    let c := instanceAtSize n pos
    Exact c ∧ StructuralSafety c n := by
  obtain ⟨accepted,size,_,_,agreement⟩ := evidenceModel n pos
  obtain ⟨d,_,exactness,result⟩ := everySize n pos
  have same := Option.some.inj (result.checked.symm.trans accepted)
  exact ⟨same ▸ exactness,joinSafety accepted size agreement result⟩

theorem structuralAnchor :
    ∃ c : Checked raw.1 raw.2, c.source.frame.header = checked.source.frame.header ∧
      StructuralSafety c header.labels.length := by
  obtain ⟨c,accepted,size,frameEq,agreement⟩ := evidenceModelAnchor
  exact ⟨c,frameEq,joinSafety accepted size agreement (transfer anchor)⟩

#print axioms structuralEverySize
run_cmd audit ``structuralEverySize
#print axioms structuralAnchor
run_cmd audit ``structuralAnchor
end F0029.Induction.Run
