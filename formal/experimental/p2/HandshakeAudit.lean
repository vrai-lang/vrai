import HandshakeSafety
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace F0029.RustSearch.Run
set_option Elab.async false
set_option maxHeartbeats 64000000

#print axioms verified
#print axioms handshake_safe
#print axioms crossed_refused

run_cmd do
  for (root, file) in [(``verified, "issuance"), (``handshake_safe, "safety"),
                        (``crossed_refused, "refusal")] do
    let axs ← Lean.collectAxioms root
    unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
      throwError "unexpected axiom in {root}"
    B0.V1.Inventory.requireClean root file

open B1.V1.Receiver.Terminal.Capture

-- A valid four-row result cannot be attached to a different invocation.
example : ¬ Handshake.Checked first { first.packet with id.run := "" } capture.2 := by
  apply crossed_refused
  right
  intro eq
  have bad : "" = first.packet.id.run := congrArg (fun q => q.id.run) eq
  exact (by decide +kernel : "" ≠ first.packet.id.run) bad

#eval IO.FS.writeFile "structural.json" (response capture.1 capture.2).compress
end F0029.RustSearch.Run
