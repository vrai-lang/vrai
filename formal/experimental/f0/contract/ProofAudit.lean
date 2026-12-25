import ProofVerify
import ProofPolicy

namespace ProofSource.Run
set_option Elab.async false
set_option maxHeartbeats 64000000

example : Certifies original target capture := verified
example : Admitted original target capture ∧ SourceSem.Safe original target := sourceReading

run_cmd Policy.check [``verified, ``sourceReading]

end ProofSource.Run
