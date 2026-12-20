import ParametricInput
import RecordGenerator

namespace F0029.Induction.Run
open Machine TypedTLA Pipeline Pipeline.SymEval Parametric
set_option maxRecDepth 32768
set_option maxHeartbeats 64000000
set_option Elab.async false

attribute [local simp] int_mem_range

run_cmd do
  let (code,count) ← Lean.ofExcept (Record.generate checked false)
  Lean.logInfo m!"{count} symbolic record returns"
  Columns.elaborate code

#print invariant
run_cmd audit ``reads
run_cmd audit ``base
run_cmd audit ``next_eq
end F0029.Induction.Run
