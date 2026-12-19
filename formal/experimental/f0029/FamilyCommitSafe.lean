import FamilyElabSafe

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 450000
set_option Elab.async false

/-- The raw request has one invariant, no auxiliaries and disabled deadlock checking. -/
theorem originalRequest :
    request.2 = "three_rms" ∧ header.carrier.text = "RM" ∧
    header.labels.map Ident.text = ["r1","r2","r3"] ∧
    header.invs.map key = ["State::consistent"] ∧ header.deadlock = false ∧
    subjects.auxiliary = [] :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,originalExport.2⟩

theorem commitPolicy (n : Nat) (pos : 0 < n) :
    ∃ t, Tr.accept (graphAt n) "three_rms" = .ok t ∧
      t.invNames = ["consistent"] ∧ t.model.M.invs = [(goalTm n).e] ∧
      t.model.M.deadlock = false ∧ (instanceAtSize n pos).source.frame.header.deadlock = false := by
  rw [← originalRequest.1]
  refine ⟨familyFull n,acceptedFull n pos,by kernel_rfl,rfl,by kernel_rfl,?_⟩
  rw [← (familyAgreement n pos).policy]
  kernel_rfl

theorem tcommitElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "three_rms" := by
  rw [← originalRequest.1]
  exact familyElabSafe n pos

theorem threeManagers :
    graphAt 3 = raw.1 ∧ raw.2 = "three_rms" ∧
    Tr.accept raw.1 "three_rms" = .ok (familyFull 3) ∧
    ElabSafe (Tr.Frontend.tr raw.1) "three_rms" := by
  rw [← originalExport.1,← originalRequest.1]
  have size : header.labels.length = 3 := by kernel_rfl
  rw [← size]
  exact ⟨original,rfl,acceptedAnchor,by rw [originalExport.1]; exact rawElabSafe⟩

#print axioms originalRequest
run_cmd audit ``originalRequest
#print axioms commitPolicy
run_cmd audit ``commitPolicy
#print axioms tcommitElabSafe
run_cmd audit ``tcommitElabSafe
#print axioms threeManagers
run_cmd audit ``threeManagers
end F0029.Induction.Run
