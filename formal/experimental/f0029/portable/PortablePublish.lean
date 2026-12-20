import PublishInput
import PortableBase
import DriverUniversal
import ProductionEndpoints

namespace F0029.Induction.Run
open Machine Pipeline.Surface

set_option Elab.async false

-- The two expected types are part of the reader. Never elaborate report text.
example : ElabSafe (Tr.Frontend.tr raw.1) raw.2 := checkedExport
example : ∀ n : Nat, 0 < n →
    ElabSafe (Tr.Frontend.tr (graphAt n)) "workers" := checkedPublish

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
