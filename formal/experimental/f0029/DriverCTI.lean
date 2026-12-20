import InductionSelect
import InductionCTI

namespace F0029.Induction.Run

-- Proposal only. No proof, witness, receipt or change to the open goal.
#eval show IO Unit from do
  let some edge := CTI.search checked 64 | return
  let some result := CTI.report checked summary edge | return
  IO.FS.writeFile "cti.json" result.compress

end F0029.Induction.Run
