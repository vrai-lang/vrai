import ProductionStartExports
import ProductionAudit

namespace B1.V1.Production.Audit

set_option maxHeartbeats 64000000

def link := [``produce,``Plan.pairing,``Bridge.singleton,``Bridge.Origin.plans,
  ``Bridge.Pairing.checkedInit,``Bridge.Pairing.ready,``F0029.Finite.ready] ++ built

run_cmd verify ``starts link true true
run_cmd verify ``Exports.ready (``starts :: ``Actions.Exports.formed :: link) false true

#print axioms starts
#print axioms Exports.ready

end B1.V1.Production.Audit
