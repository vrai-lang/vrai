import RustSearchVerify
import RustSearchReading

/- Run on each verified capture. No model-specific input to the projections. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode ≠ .proofOnly ∧
      ((capture.1.id.model = "one_proc" ∧ capture.2 = .closure 3 ∧
        ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.closure 2) s) ∨
       (capture.1.id.model = "two_procs" ∧
        capture.2 = .invariant "State::no_lost_update" 0 0 5 ∧
        ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.invariant "State::no_lost_update" 1 0 5) s ∧
        ¬ ReceiptFor capture.1 (.invariant "State::no_lost_update" 0 1 5) s)) := by
  obtain ⟨s, h⟩ := verified.receipt
  refine ⟨s, h, by rw [h.engine]; decide, ?_⟩
  have verdict := h.production
  have fixed : (capture.1.id.model = "one_proc" ∧ capture.2 = .closure 3) ∨
      (capture.1.id.model = "two_procs" ∧
       capture.2 = .invariant "State::no_lost_update" 0 0 5) := by decide +kernel
  rcases fixed with ⟨name, r⟩ | ⟨name, r⟩
  · rw [r] at verdict
    exact .inl ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩
  · rw [r] at verdict
    exact .inr ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad)),
      fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``Links.restrictions
run_cmd Induction.audit ``Established.receipt
run_cmd Induction.audit ``ReceiptFor.source
run_cmd Induction.audit ``ReceiptFor.result_eq
run_cmd Induction.audit ``ReceiptFor.production
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
