import B1SafetyProduced
import B1SafetyAudit

namespace B1.V1.Safety.Audit
set_option maxHeartbeats 64000000

-- Include the producer and its start adapter in the same dependency
-- walk as both transfers. This audit imports no executable controls.
run_cmd verify ``produced ([``Production.starts,``Production.produce,
    ``Production.Plan.pairing,``Production.Plan.equations,``Production.plan,
    ``LoadProof.close,``Bridge.singleton,``Bridge.Origin.plans,``Actions.fromFrame,
    ``F0029.Machine.produce_complete,``F0029.Machine.Checked.safe_iff,
    ``safe_iff,``source_iff] ++ safetyPath)

end B1.V1.Safety.Audit
