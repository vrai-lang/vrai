import RustSearchVerify
import RustSearchReading

/- Downstream controls only. The same installed proof handles both
   requests on the self-loop. Neither receipt can replace the other. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

-- A disabled next action would also give a one-state cover with
-- deadlock checking off. Require one emission of the captured start.
def loops (p : Packet) : Bool :=
  match SourceSem.load p.graph p.id.model with
  | .ready ctx [x] =>
    match SourceSem.step ctx x with
    | .done [y] false => decide (y = x ∧ sourceRows p.program (Kernel.rawRows p.answer) = some [x])
    | _ => false
  | _ => false

theorem selfLoop : loops capture.1 = true := by decide +kernel

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      ((capture.1.id.model = "singleton_safe" ∧ capture.2 = .closure 1 ∧
        ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.invariant "State::terminated" 0 0 1) s) ∨
       (capture.1.id.model = "singleton_bad" ∧
        capture.2 = .invariant "State::terminated" 0 0 1 ∧
        ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
        ¬ ReceiptFor capture.1 (.closure 1) s)) := by
  obtain ⟨s, h⟩ := verified.receipt
  refine ⟨s, h, h.engine, ?_⟩
  have verdict := h.production
  have fixed : (capture.1.id.model = "singleton_safe" ∧ capture.2 = .closure 1) ∨
      (capture.1.id.model = "singleton_bad" ∧
       capture.2 = .invariant "State::terminated" 0 0 1) := by decide +kernel
  rcases fixed with ⟨name, r⟩ | ⟨name, r⟩
  · rw [r] at verdict
    exact .inl ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩
  · rw [r] at verdict
    exact .inr ⟨name, r, verdict, fun bad => (nomatch r.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``selfLoop
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
