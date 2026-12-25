import RustSearchVerify
import RustSearchReading

namespace F0029.RustSearch.Kernel
set_option Elab.async false
set_option maxRecDepth 32768

-- Remove the interior state, leaving the correct initial and blocked endpoints.
private def skipStep (p : Packet) : Packet :=
  {p with answer := .deadlock ((rawRows p.answer).eraseIdx 1)}

theorem missingRow :
    (rawRows (skipStep capture.1).answer).length = 2 ∧
    (checkComponents (skipStep capture.1) capture.2.1).toOption.isNone = true := by
  constructor <;> decide +kernel

#print axioms missingRow
run_cmd Induction.audit ``missingRow
end F0029.RustSearch.Kernel

/- Test-only consumer of the proved input. The blocked trace refutes the
   mandatory obligation, never the named predicate that holds at x = 2. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      s.binding.deadlock.enabled = true ∧ s.binding.deadlock ≠ .absent ∧
      capture.1.observed.mandatory = ["initialization","type_checks","deadlock"] ∧
      capture.1.observed.exit = 11 ∧ capture.1.id.model = "halt" ∧ capture.2 = .deadlock 3 ∧
      ElabUnsafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
      ¬ ReceiptFor capture.1 (.deadlock 2) s ∧
      ¬ ReceiptFor capture.1 (.invariant "State::bounded" 0 0 3) s ∧
      ¬ ReceiptFor capture.1 (.closure 3) s := by
  obtain ⟨s,h⟩ := verified.receipt
  obtain ⟨a,eq,_⟩ := h.checked
  have bound : a.binding = Kernel.admitted :=
    _root_.Scope.bound_unique a.bound (Option.some_get _).symm
  have enabled : capture.1.program.model.deadlock = true := by kernel_rfl
  have count : capture.2 = .deadlock 3 := by kernel_rfl
  have verdict := h.production
  rw [count] at verdict
  exact ⟨s,h,h.engine,by rw [eq,a.deadlockPolicy.2.1,enabled],
    by rw [eq,bound]; decide +kernel,
    by rw [a.deadlockPolicy.1,enabled]; rfl,by kernel_rfl,by kernel_rfl,count,verdict,
    fun bad => (nomatch count.symm.trans (h.result_eq bad)),
    fun bad => (nomatch count.symm.trans (h.result_eq bad)),
    fun bad => (nomatch count.symm.trans (h.result_eq bad))⟩

#print axioms consumed
run_cmd Induction.audit ``Links.deadlockPolicy
run_cmd Induction.audit ``Links.restrictions
run_cmd Induction.audit ``Established.receipt
run_cmd Induction.audit ``ReceiptFor.source
run_cmd Induction.audit ``ReceiptFor.result_eq
run_cmd Induction.audit ``ReceiptFor.production
run_cmd Induction.audit ``consumed
end F0029.RustSearch.Run
