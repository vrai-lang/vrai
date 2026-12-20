import FamilyOutcomeTransfer
import InstanceTransfer

/- Use the family translation and outcome proofs at the original size.
No family safety proof or choice of fixed certificate is needed here. -/
namespace F0029.Induction.Run
open Machine Instance Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

theorem linkedAt (n : Nat) (pos : 0 < n) :
    Linked (graphAt n, request.2) (familyFull n) := by
  refine ⟨acceptedFull n pos,?_⟩
  intro c
  have eq := Option.some.inj ((admitted n pos).symm.trans (produce_complete c))
  subst c
  exact familyAgreement n pos

theorem exportLinked : Linked raw (familyFull header.labels.length) := by
  have link := linkedAt header.labels.length (of_decide_eq_true (by kernel_rfl))
  rw [original] at link
  rw [← originalExport.1]
  exact link

#print axioms exportLinked
run_cmd audit ``exportLinked
end F0029.Induction.Run
