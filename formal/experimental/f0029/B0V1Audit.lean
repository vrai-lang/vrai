import RustSearchVerify
import B0V1Inventory

/-! Consume the compiled issuing theorem before exporting its answer.
    The inventory belongs to the issuing module, excluding this observer. -/
namespace F0029.RustSearch.Run
open B0.V1
set_option Elab.async false
set_option maxHeartbeats 64000000

example : CheckedPacket contract capture.1 capture.2 := verified
run_cmd Inventory.requireClean ``verified "verified"
#eval IO.FS.writeFile "verified.json" (response capture.1 capture.2).compress
#eval IO.FS.writeFile "contract" contract

end F0029.RustSearch.Run
