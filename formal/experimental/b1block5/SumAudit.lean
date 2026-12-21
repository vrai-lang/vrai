import PourResults
import SumControls
import B0V1Inventory

open Lean B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def scalar (root : Name) (extra : List Name) : Inspect Unit := do
  requireClean root root.toString
  let nodes ← constants (← getEnv) root
  for name in [``Receiver.Derives.project,``Receiver.Derives.add,``Receiver.Rel.readField,
      ``Receiver.Rel.derive,``Receiver.Result.add,``F0029.B0.project_get,``Flat.checked] ++ extra do
    unless nodes.contains name do throwError "missing {name} in {root}"

-- The two occurrences must both use the production helper pass, the
-- original body meter, the field induction and the strict hidden binding.
private def application (root : Name) (observed : Bool := false) : Inspect Unit := do
  let required := [``Receiver.atSite,``Receiver.Inside.budget,``Strict.root_room,``Strict.call_room,
    ``Pass.source,``Pass.Source.buildLeaves,``Pass.finish,``Pass.Source.listed,``Pass.prices,
    ``Receiver.stageFirst,``Strict.children_of_ih,``Strict.runs,
    ``Receiver.Scope.hidden,``Receiver.Rel.staged,``F0029.Machine.ValueIn.complete]
  scalar root (required ++ (if observed then [``Receiver.Result.outcome,``Receiver.saves] else []))
  let env ← getEnv
  let nodes ← constants env root
  for name in [``Leaf.root,`F0029.Machine.readSource,`F0029.Machine.produce] do
    if nodes.contains name then throwError "unexpected {name} in {root}"
  for (m,_) in ← imports env root do
    if [`LeafGraphs,`PassGraph,`ChainGraphs,`ScalarSelection,`ScalarSamples].contains m then
      throwError "sample dependency {m} in {root}"

run_cmd application ``Receiver.Pour.pourFive
run_cmd application ``Receiver.Pour.pourThree
run_cmd application ``Receiver.Pour.firstResult true
run_cmd application ``Receiver.Pour.secondResult true
run_cmd requireClean ``Receiver.Result.add "Receiver.Result.add"
run_cmd scalar ``Receiver.Tests.permuted []
run_cmd scalar ``Receiver.Tests.shadowSum [``Receiver.Derives.flat,``Flat.derive,
  ``Flat.subtraction,``Receiver.extend]
run_cmd requireClean ``Receiver.Derives.flat "Receiver.Derives.flat"
run_cmd requireClean ``Receiver.Derives.project "Receiver.Derives.project"
run_cmd requireClean ``Receiver.Derives.add "Receiver.Derives.add"
run_cmd requireClean ``Receiver.Inside.budget "Receiver.Inside.budget"
run_cmd requireClean ``Receiver.stageFirst "Receiver.stageFirst"
run_cmd requireClean ``Receiver.atSite "Receiver.atSite"
run_cmd requireClean ``Receiver.Pour.original "Receiver.Pour.original"
run_cmd requireClean ``Receiver.Pour.below "Receiver.Pour.below"
run_cmd requireClean ``Receiver.Pour.inhabitants "Receiver.Pour.inhabitants"
run_cmd requireClean ``Receiver.Tests.boundary "Receiver.Tests.boundary"
run_cmd requireClean ``Receiver.Tests.overflow "Receiver.Tests.overflow"
run_cmd requireClean ``Receiver.Tests.short "Receiver.Tests.short"

#print axioms Receiver.Result.add
#print axioms Receiver.Derives.flat
#print axioms Receiver.Derives.project
#print axioms Receiver.Derives.add
#print axioms Receiver.Tests.permuted
#print axioms Receiver.Tests.shadowSum
#print axioms Receiver.Inside.budget
#print axioms Receiver.stageFirst
#print axioms Receiver.atSite
#print axioms Receiver.Pour.original
#print axioms Receiver.Pour.below
#print axioms Receiver.Pour.inhabitants
#print axioms Receiver.Tests.boundary
#print axioms Receiver.Tests.overflow
#print axioms Receiver.Tests.short
#print axioms Receiver.Pour.pourFive
#print axioms Receiver.Pour.pourThree
#print axioms Receiver.Pour.firstResult
#print axioms Receiver.Pour.secondResult
