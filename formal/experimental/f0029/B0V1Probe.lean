import B0V1PacketControls
import B0V1Inventory

/-! Enforce both bans on each compiled subject, including the proof
    about the actual quoted packet. No installation or issuance authority. -/
namespace F0029.B0.V1
set_option maxHeartbeats 64000000
set_option Elab.async false
run_cmd Inventory.requireClean ``certify "source"
run_cmd Inventory.requireClean ``complete "translation"
run_cmd Inventory.requireClean ``attach "packet"
run_cmd Inventory.requireClean ``Control.frameAgreement "capture"
run_cmd Inventory.requireClean ``RustSearch.Run.verified "verified"
end F0029.B0.V1
