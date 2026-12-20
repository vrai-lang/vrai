import B0V1PacketControls
import B0V1Inventory

/-! Feasibility diagnostic. Enforce both bans on the source theorems.
    Report packet imports separately until the shared validators split.
    No installation or issuance authority. -/
namespace F0029.B0.V1
set_option maxHeartbeats 64000000
set_option Elab.async false
run_cmd Inventory.requireClean ``certify "source"
run_cmd Inventory.requireClean ``complete "translation"
run_cmd do
  for (n,file) in [(``attach,"packet"),(``Control.attached,"capture")] do
    let (used,_) ← Inventory.inspect n file
    unless used.isEmpty do throwError "legacy constants from {n}: {used}"
end F0029.B0.V1
