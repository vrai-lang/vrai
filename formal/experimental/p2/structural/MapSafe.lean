import RustSearchVerify

namespace F0029.RustSearch.Run
open F0029.MapRows
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 32768

theorem source_safe : SourceSem.Safe capture.1.graph capture.1.id.model := verified.safety

#print axioms source_safe
end F0029.RustSearch.Run
