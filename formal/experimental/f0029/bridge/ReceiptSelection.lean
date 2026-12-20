import ReceiptAnchor
import DriverUniversal

/- Recompute admission from the unmodified family export, not from the
   proposed receipt. There is no Rust search or result in this module. -/
namespace F0029.Bridge
open Induction.Run RustSearch Machine
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 8000000

def call : _root_.Scope.Invocation := ⟨raw.2,invocation raw.2⟩

def classified := _root_.Scope.admitted limits raw.1 call

def expected := classified.get (by decide +kernel)

theorem selectedAnchor : Selected target call.options expected := by
  constructor
  · unfold _root_.Scope.Bound
    kernel_rfl
  all_goals first | kernel_rfl | exact ⟨by kernel_rfl,by kernel_rfl⟩

theorem originalSubject :
    graphAt header.labels.length = raw.1 ∧ target.source.size = header.labels.length ∧
    Family.Agreement raw.1 raw.2 requestedFamily header.labels.length
      target.source.frame.header := by
  exact ⟨original.trans (congrArg Prod.fst inputExact),by kernel_rfl,productionAnchor⟩

#print axioms selectedAnchor
#print axioms originalSubject
run_cmd Induction.audit ``selectedAnchor
run_cmd Induction.audit ``originalSubject
end F0029.Bridge
