import InstanceRustGraph
import SemOutcomeLostUpdate

/- Test-only application of the production checker proof on the exact #581
   graph. The upstream instances supply the binding and semantic checks. -/
namespace F0029.RustSearch.Fixture
open _root_.SourceSem SourceSem.Domain SourceSem.Outcome SourceSem.Fixtures
open SourceSem.VerdictControls _root_.Scope.ReceiptJoint

set_option Elab.async false
set_option maxRecDepth 32768

theorem entry : Instance.Run.subject.1.entry = "specs/lost_update.spock" := by
  rw [Kernel.sameInput]
  kernel_rfl

theorem one_proc :
    FiniteClaim lim lostUpdate "one_proc" (engine "one_proc").options ∧
      SourceSem.Outcome.Agrees lostUpdate "one_proc" bindingOne := by
  obtain ⟨_, plain⟩ := Kernel.accepted false
  exact SourceSem.Outcome.LostUpdate.one_proc_claim plain

#print axioms entry
#print axioms one_proc
run_cmd Induction.audit ``entry
run_cmd Induction.audit ``one_proc

end F0029.RustSearch.Fixture
