import ReadBackAgreement
import ReadBackAudit

namespace F0029.RustSearch.ReadBack.Tests

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

theorem exactOperations :
    tailAgreement.recorded.st.effects = [("Log","Tail",["new","append","last"])] ∧
    zeroAgreement.recorded.st.effects = [("Log","Zero",["new","append","last"])] := by
  rw [tailAgreement.recorded.exactTable,zeroAgreement.recorded.exactTable]
  constructor <;> kernel_rfl

run_cmd do
  audit [``Identity.pinned, ``tailInput, ``zeroInput,
    ``Production.Selected.enter, ``Production.split_pass, ``Production.Selected.complete,
    ``tailPlan, ``zeroPlan,
    ``TailPlain.accepts, ``TailRecorded.accepts, ``ZeroPlain.accepts, ``ZeroRecorded.accepts,
    ``agreement, ``Agreement.determines, ``tailAgreement, ``zeroAgreement,
    ``excludeCrossedTables, ``neitherPlain, ``exactOperations]
  IO.println "PASS production checker agreement only, no issuance"

end F0029.RustSearch.ReadBack.Tests
