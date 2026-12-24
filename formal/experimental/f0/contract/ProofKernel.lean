import ProofAdmission
import TupleDischarge

namespace ProofSource.Kernel
open Run
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

#time theorem established : Certifies original target proposed := by
  refine ⟨admission, ?_⟩
  prove_tuple

end ProofSource.Kernel
