import Mapping
import SourceIndex

namespace F0029.Indexed.Sample
open RustSearch
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

-- The planner sees only the quoted packet. Its output must agree with
-- the mapping in the original order and pass independent evaluation.
elab "sourceBlocks%" width:num : term => do
  let p := Kernel.capture.1
  let some ss := sourceRows p.program (Kernel.rawRows p.answer)
    | throwError "cannot map source rows"
  let .ready c _ := SourceSem.load p.graph p.id.model
    | throwError "cannot load the source model"
  unless width.getNat > 0 do throwError "empty source block"
  return Lean.toExpr (← SourceIndex.timedPlan c ss width.getNat)

noncomputable def proposed : SourceIndex.Plan := sourceBlocks% 32

theorem sourceExact : proposed.table.flatten = states := by decide +kernel
theorem sourceStarts : SourceSem.Chunks.startsIn packet.graph packet.id.model states = true :=
  by decide +kernel

-- One nominal difference at the same ordinal. Require both occurrences
-- of a repeated successor, and distinguish invalid addresses from values.
private def a := SourceSem.Val.atom "left" 0
private def t : SourceIndex.Table := [[a], [.atom "right" 0]]

example : SourceIndex.targets t [a, a] [(0,0), (0,0)] = true := by decide +kernel
theorem wrongTarget : SourceIndex.targets t [a] [(1,0)] = false := by decide +kernel
theorem missingTarget : SourceIndex.targets t [a, a] [(0,0)] = false := by decide +kernel
theorem invalidTarget : SourceIndex.targets t [a] [(0,1)] = false := by decide +kernel
theorem extraTarget : SourceIndex.targets t [a] [(0,0), (0,0)] = false := by decide +kernel

#print axioms sourceExact
#print axioms sourceStarts
#print axioms wrongTarget
#print axioms missingTarget
#print axioms invalidTarget
#print axioms extraTarget
end F0029.Indexed.Sample
