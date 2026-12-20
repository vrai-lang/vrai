import ProductionAudit

namespace F0029.Installed
open StatementAudit Induction.Run
set_option maxHeartbeats 64000000
set_option maxRecDepth 32768

-- These are genuine theorems. One assumes realization, the other covers
-- only the anchor. Neither can stand in for unconditional family safety.
run_cmd Lean.Elab.Command.liftTermElabM do
  let weaker := ``Bridge.Generated.production
  for bad in [weaker, anchor] do
    if (← referenceOK bad ``familyReference).isNone then
      throwError "weakened family endpoint passed reference comparison"
  let errors ← allowlistErrors [weaker, anchor] [`InductionSelect, `ParametricInput] policy
  unless errors.any (·.contains "forbidden F0029.Bridge.Generated.Realized") do
    throwError "proof-side realization premise escaped policy: {errors}"
  let stale := ledger.map fun e =>
    if e.endpoint == family && e.kind == .statement then {e with digest := "0"} else e
  let rejected ← check [family, anchor] [``summary] stale [``raw]
  unless rejected.any (·.contains "unclassified statement") do
    throwError "changed statement digest accepted: {rejected}"
  if (← check [] [] []).isEmpty then throwError "empty inventory accepted"
  IO.println "PASS #577 reference, premise, digest and empty inventory controls"

end F0029.Installed
