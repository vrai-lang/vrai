import ReadBackAudit
import ReadBackBoundaryControls
import ReadBackFlowControls

namespace F0029.RustSearch.ReadBack.Tests

run_cmd do
  audit [``selected, ``previous, ``positive, ``conflict, ``dropped, ``crossedKey,
    ``identities, ``crossed, ``renamed, ``crossedCalls, ``committed_once, ``inputs,
    ``erasedCollision, ``crossedRows, ``malformed, ``order, ``admissions, ``stillPlain, ``refused]
  IO.println "PASS read-back admission only, no issuance"

end F0029.RustSearch.ReadBack.Tests
