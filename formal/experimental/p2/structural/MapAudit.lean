import MapSafe
import B0V1Inventory

namespace F0029.RustSearch.Run
open F0029.MapRows
set_option Elab.async false
set_option maxHeartbeats 64000000
set_option maxRecDepth 32768

#print axioms structural
#print axioms checked

run_cmd do
  for root in [``verified,``source_safe,``structural,``checked,``F0029.MapRows.ordered,``original,``executed,``schema] do
    let axs ← Lean.collectAxioms root
    unless axs.all (fun a => [``propext, ``Quot.sound, ``Classical.choice].contains a) do
      throwError "unexpected dependency for {root}"
    B0.V1.Inventory.requireClean root root.getString!

end F0029.RustSearch.Run
