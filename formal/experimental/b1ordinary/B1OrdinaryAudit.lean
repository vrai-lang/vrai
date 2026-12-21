import B0V1Inventory
import B1OrdinaryControls

open Lean F0029.B0.V1.Inventory
open B1.V1.Scheduled

set_option maxHeartbeats 64000000

private def audit (root : Name) : Inspect Unit := do
  requireClean root root.toString
  let deps ← constants (← getEnv) root
  for name in [``Ordinary, ``Surface.Check.checkModel, ``Surface.Check.markRecursion,
      ``B1.OrdinaryProof.mark, ``B1Feas.worklist, ``B1Feas.Clear, ``B1Feas.finish] do
    unless deps.contains name do throwError "missing {name} in {root}"
  for name in [`sorryAx, `F0029.B0.V1.noCalls, `B1Feas.die_checked,
      `B1Feas.chain_checked, ``validate] do
    if deps.contains name then throwError "unexpected {name} in {root}"

run_cmd audit ``OrdinaryTests.dieHard
run_cmd audit ``OrdinaryTests.meter
run_cmd audit ``OrdinaryTests.rotor
run_cmd requireClean ``B1.OrdinaryProof.mark "ordinary-mark"
#print axioms B1.OrdinaryProof.success
#print axioms B1.OrdinaryProof.mark
