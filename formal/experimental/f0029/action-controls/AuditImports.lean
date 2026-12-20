import DriverInput
import Pipeline.SymEval
import ParametricGenerator

/-! The external imports of the three frozen trial modules. No graph input. -/
open F0029.Induction F0029.Machine

set_option Elab.async false

run_cmd
  let env ← Lean.getEnv
  for name in [`Surface.Check.St, `Pipeline.Surface.Tr.stepActOf] do
    if env.contains name then throwError "recording dependency: {name}"
  let mut names := #[]
  for m in env.header.moduleNames do
    unless [`Init, `Std, `Lean].any (·.isPrefixOf m) do
      names := names.push m.toString
  IO.FS.writeFile "imports.txt" (String.intercalate "\n" names.toList ++ "\n")

#print axioms Body.typed
#print axioms Body.preserves
#print axioms Checked.typed
#print axioms Checked.successors
run_cmd audit ``Body.typed
run_cmd audit ``Body.preserves
run_cmd audit ``Checked.typed
run_cmd audit ``Checked.successors
