import InstanceRustInventory
import Lean.Util.CollectAxioms

/- One compilation per private input, after transport validation. Re-read
   the input here and bind it to the proved packet and result. This
   has no receipt-writing side effect. -/
namespace F0029.RustSearch.Run

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000

def capture : Packet × Result := rustCapture%

-- The provider import fixes the contract before elaboration. The equality
-- and proof below are identical for every provider.
theorem verified : packetContract% capture.1 capture.2 := by
  have same : capture = Kernel.proposedPacket := by kernel_rfl
  rw [same]
  exact Kernel.established

#print axioms verified

run_cmd do
  let axs ← Lean.collectAxioms ``verified
  unless axs.all (fun x => [``propext, ``Classical.choice, ``Quot.sound].contains x) do
    throwError "unapproved dependency in Rust search verification"

end F0029.RustSearch.Run
