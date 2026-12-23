import ProjectionTest

namespace ProjectionTest
open Lean F0029.B0.V1.Inventory in
run_cmd do
  for n in [``projected,``fixedScope,``rejectFull,``rejectShift] do
    let axs ← collectAxioms n
    unless axs.all (fun a => [``propext,``Classical.choice,``Quot.sound].contains a) do
      throwError "unexpected axiom {n} {axs}"
    logInfo m!"AUDIT {n} {axs}"
    requireClean n n.toString
end ProjectionTest
