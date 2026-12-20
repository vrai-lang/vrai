import InstanceRustGraph
import SemOutcomeLostUpdate

/- Test-only application of the production checker proof on the exact #581
   graph. The upstream instances supply the binding and semantic checks. -/
namespace F0029.RustSearch.Fixture
open _root_.SourceSem SourceSem.Domain SourceSem.Outcome SourceSem.Fixtures
open SourceSem.VerdictControls _root_.Scope.ReceiptJoint

set_option Elab.async false
set_option maxRecDepth 32768

theorem two_procs :
    FiniteViolation lim lostUpdate "two_procs" (engine "two_procs").options twoProcs lost ∧
      EngineNames lostUpdate "two_procs" twoProcs lost ∧
      SourceSem.Outcome.Agrees lostUpdate "two_procs" bindingTwo ∧
      bindingTwo.reads (.predicateFalse 0) = some (.invariant lostOcc) := by
  obtain ⟨_, plain⟩ := Kernel.accepted false
  exact SourceSem.Outcome.LostUpdate.two_procs_reported plain

#print axioms two_procs
run_cmd Induction.audit ``two_procs

end F0029.RustSearch.Fixture
