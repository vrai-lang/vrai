import PublishInput
import PortableBase
import DriverUniversal
import ProductionEndpoints

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option Elab.async false

-- Retain the reader's two expected expressions for structural comparison
-- in a separate environment. Never elaborate report text.
def expectedExport : Prop := ElabSafe (Tr.Frontend.tr raw.1) raw.2
def expectedPublish : Prop := ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers"

example : expectedExport := checkedExport
example : expectedPublish := checkedPublish

run_cmd do
  audit ``checkedExport
  audit ``checkedPublish
  audit ``slotAgreement
  audit ``originalRequest
  let actual ← IO.FS.readFile "claim.json"
  unless actual == Portable.publish.subject.compress do
    throwError "reconstructed family subject disagrees with verifier"

#print axioms checkedExport
#print axioms checkedPublish

end F0029.Induction.Run
