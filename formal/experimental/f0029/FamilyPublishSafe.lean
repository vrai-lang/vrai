import FamilyElabSafe

namespace F0029.Induction.Run
open _root_.Surface Family.Decl Pipeline.Surface Pipeline.Surface.Tr

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000
set_option Elab.async false

theorem originalRequest :
    header.invs.map key = ["State::recorded"] ∧ header.deadlock = true ∧
    request.2 = "workers" ∧ route.state = "State" :=
  ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem publishElabSafe (n : Nat) (pos : 0 < n) :
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" := by
  rw [← originalRequest.2.2.1]
  exact familyElabSafe n pos

#print axioms originalRequest
run_cmd audit ``originalRequest
#print axioms publishElabSafe
run_cmd audit ``publishElabSafe
end F0029.Induction.Run
