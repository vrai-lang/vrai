import TupleDischarge
import FieldBoundary

namespace TupleProof
open SourceSem
set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option Elab.async false

#time theorem handshake : Safe F0.Phase3.handshake "mc" := by prove_tuple

end TupleProof
