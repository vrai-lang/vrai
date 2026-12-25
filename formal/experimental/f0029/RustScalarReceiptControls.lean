import RustSearchVerify
import RustSearchReading

namespace F0029.RustSearch.Kernel
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

private def dropSuccessor (p : Packet) : Packet :=
  let rest := (rawRows p.answer).eraseIdx 1
  {p with answer := .closure rest, distinct := rest.length}

theorem missingRow :
    (dropSuccessor capture.1).distinct = 3 ∧
    (checkComponents (dropSuccessor capture.1) capture.2.1).toOption.isNone = true := by
  constructor <;> decide +kernel

#print axioms missingRow
run_cmd Induction.audit ``missingRow
end F0029.RustSearch.Kernel

/- Test the default-enabled policy on the original handshake capture. -/
namespace F0029.RustSearch.Run
open Pipeline.Surface
set_option Elab.async false
set_option maxRecDepth 32768

theorem consumed :
    ∃ s, ReceiptFor capture.1 capture.2 s ∧ s.binding.mode = .engineLinked ∧
      s.binding.deadlock = .absent ∧ s.binding.deadlock.enabled = true ∧
      capture.1.observed.mandatory = ["initialization","type_checks","deadlock"] ∧
      capture.1.id.model = "mc" ∧ capture.2 = .closure 4 ∧
      ElabSafe (Tr.Frontend.tr capture.1.graph) capture.1.id.model ∧
      ¬ ReceiptFor capture.1 (.closure 3) s := by
  obtain ⟨s,h⟩ := verified.receipt
  obtain ⟨a,eq,_⟩ := h.checked
  have bound : a.binding = Kernel.admitted :=
    _root_.Scope.bound_unique a.bound (Option.some_get _).symm
  have enabled : capture.1.program.model.deadlock = true := by kernel_rfl
  have count : capture.2 = .closure 4 := by kernel_rfl
  have safe := h.production
  rw [count] at safe
  exact ⟨s,h,h.engine,by rw [eq,bound]; kernel_rfl,
    by rw [eq,a.deadlockPolicy.2.1,enabled],
    by rw [a.deadlockPolicy.1,enabled]; rfl,by kernel_rfl,count,safe,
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
