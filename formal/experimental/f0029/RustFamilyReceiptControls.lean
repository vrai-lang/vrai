import RustSearchVerify
import RustSearchReading

-- Keep the original deletion at index 1, independent of the executable
-- readiness test that deletes the all-committed state.
namespace F0029.RustSearch.Kernel
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

private def dropSuccessor (p : Packet) : Packet :=
  let rest := (rawRows p.answer).eraseIdx 1
  {p with answer := .closure rest, distinct := rest.length}

theorem missingRow :
    (dropSuccessor capture.1).distinct = 33 ∧
    (checkComponents (dropSuccessor capture.1) capture.2.1).toOption.isNone = true := by
  constructor <;> decide +kernel

#print axioms missingRow
run_cmd Induction.audit ``missingRow
end F0029.RustSearch.Kernel

/- Downstream only. Exercise the same projection as Lost Update against
   the newly checked family packet, without importing a fixture. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      capture.1.id.model = "three_rms" ∧ capture.2 = .closure 34 ∧
      ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
      ¬ ReceiptFor capture.1 (.closure 33) s := by
  obtain ⟨s, h⟩ := verified.receipt
  have count : capture.2 = .closure 34 := by kernel_rfl
  have safe := h.production
  rw [count] at safe
  exact ⟨s, h, h.engine, by kernel_rfl, count, safe,
    fun bad => (nomatch count.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``Links.restrictions
run_cmd Induction.audit ``Established.receipt
run_cmd Induction.audit ``ReceiptFor.source
run_cmd Induction.audit ``ReceiptFor.result_eq
run_cmd Induction.audit ``ReceiptFor.production
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
