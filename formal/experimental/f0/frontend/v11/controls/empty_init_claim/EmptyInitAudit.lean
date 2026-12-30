import EmptyInitGrades
import GradeRelease

/-! Run on imported proof objects, with no report, vote or grade output file. -/
open EmptyInitControls GradeStatementV11 Lean Elab
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 24000000

example : GradeRelease.forDriver (matchAt 2) = none := kernel_rfl%
example : GradeRelease.forDriver mismatch = some mismatch := kernel_rfl%
example : GradeRelease.forDriver { mismatch with matched := true } = none := kernel_rfl%
example : GradeRelease.forDriver { mismatch with actual := ⟨.deadlock, none⟩ } = none := kernel_rfl%
example : GradeRelease.forDriver ⟨2, ⟨.ok, none⟩, ⟨.ok, none⟩, none, none, true⟩ =
    some ⟨2, ⟨.ok, none⟩, ⟨.ok, none⟩, none, none, true⟩ := kernel_rfl%

def rejectSwap (grade proof : Name) : Command.CommandElabM Unit := do
  try
    GradeRelease.auditGrade grade proof ``Raw.emptyInit
  catch e =>
    unless (← e.toMessageData.toString).contains "grade without its raw proof" do throw e
    logInfo m!"Rejected {grade} with {proof}"
    return
  throwError "accepted a grade without its own proof"

run_cmd GradeRelease.auditGrade ``inheritedGrade ``inherited ``Raw.emptyInit
run_cmd GradeRelease.auditGrade ``shiftedGrade ``shifted ``Raw.emptyInit
run_cmd GradeRelease.auditGrade ``filteredGrade ``filtered ``Raw.emptyInit
run_cmd GradeRelease.auditGrade ``successGrade ``success ``Raw.source
run_cmd rejectSwap ``inheritedGrade ``shifted
run_cmd rejectSwap ``wrappedGrade ``inherited

#print axioms EmptyInitStatementV11.certify
#print axioms inheritedGrade
#print axioms successGrade
