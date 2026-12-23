import RustSearchVerify
import B0V1Inventory
import Lean.Util.CollectAxioms

namespace F0029.RustSearch.Run
set_option Elab.async false
set_option maxHeartbeats 64000000

#print axioms verified
run_cmd do
  let axs ← Lean.collectAxioms ``verified
  unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
    throwError "unexpected issuance axiom"
  let (used, loaded) ← B0.V1.Inventory.inspect ``verified "issuance"
  -- The recording contract proves production translation. B0 excludes it.
  if (← IO.FS.readFile "route") == "vrai.b0-source/1" then
    unless used.isEmpty && loaded.isEmpty do throwError "legacy B0 dependency"
  else
    unless (← IO.FS.readFile "route") == "vrai.recording/1" && !used.isEmpty do
      throwError "missing recording translation"
end F0029.RustSearch.Run
