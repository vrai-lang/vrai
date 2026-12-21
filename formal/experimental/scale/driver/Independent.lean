import Mapping

namespace F0029.Indexed.Sample
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

-- Use the reviewed source decomposition. The final proof covers the
-- remaining suffix even if the untrusted number of chunks is too small.
open Lean Elab Tactic in
elab "checkSource" : tactic => do
  let p := RustSearch.Kernel.capture.1
  let some ss := RustSearch.sourceRows p.program (RustSearch.Kernel.rawRows p.answer)
    | throwError "cannot price source rows"
  let plan := SourceSem.Chunks.plan p.graph p.id.model ss 112
  RustSearch.Kernel.scanAll plan

theorem independent : SourceSem.checkSafe packet.graph packet.id.model states = true := by
  refine SourceSem.Chunks.finish (by decide +kernel) ?_
  checkSource

#print axioms independent
end F0029.Indexed.Sample
