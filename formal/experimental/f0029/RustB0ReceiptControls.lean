import RustSearchVerify
import RustSearchReading

/- Test-only consumption of the exact packet. No production declarations,
   model or schedule are supplied here. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      ((capture.1.id.model = "b0_safe" ∧ capture.2 = .closure 2 ∧
        ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.closure 1) s) ∨
       (capture.1.id.model = "b0_bad" ∧
        capture.2 = .invariant "Lamps::daylight" 2 2 2 ∧
        ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.invariant "Lamps::daylight" 1 2 2) s ∧
        ¬ ReceiptFor capture.1 (.invariant "Lamps::daylight" 2 1 2) s)) := by
  obtain ⟨s, h⟩ := verified.receipt
  refine ⟨s, h, h.engine, ?_⟩
  have verdict := h.production
  have fixed : (capture.1.id.model = "b0_safe" ∧ capture.2 = .closure 2) ∨
      (capture.1.id.model = "b0_bad" ∧
       capture.2 = .invariant "Lamps::daylight" 2 2 2) := by decide +kernel
  rcases fixed with ⟨name, r⟩ | ⟨name, r⟩
  · rw [r] at verdict
    exact .inl ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩
  · rw [r] at verdict
    exact .inr ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad)),
      fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
