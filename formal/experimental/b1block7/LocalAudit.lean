import ListControls
import B0V1Inventory

open Lean B1.V1 B1.V1.Receiver B1.V1.Receiver.Nested F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def audit (root : Name) (required : List Name := []) (generic := false) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for name in required do
    unless nodes.contains name do throwError "missing {name} in {root}"
  if generic then
    for name in [``Receiver.supported,``Receiver.statementFree,
        ``Receiver.recursive,``Receiver.compile,``Receiver.atSite,``Receiver.invoke] do
      if nodes.contains name then throwError "unexpected {name} in {root}"
    for (m,_) in ← imports env root do
      if [`NestedGraph,`NestedAutomatic,`NestedControls,`ScalarRoutes,`FieldGraphs,
          `ScalarResidual,`ExportWalk,`ReceiverLet,`PourCalls,`ScalarSamples].contains m then
        throwError "unexpected {m} in {root}"

private def inlineRules := [``deriveShared,``Flat.single,``Flat.Inline.letOne,
  ``F0029.Raw.Checked.bind,``F0029.Raw.Checked.unhinted,``F0029.Raw.produce,
  ``Locals.reading]

private def orderedRules := [``Locals.ordered,``Locals.Steps.actual,``Locals.Body.cons,
  ``Locals.Body.emit,``Prefix.under,``Rel.enter,``Rel.seed,``ReadAt.emit,
  ``F0029.Machine.localBindings,``SourceSem.blockWith,``F0029.Machine.ValueIn.complete]

run_cmd audit ``deriveShared inlineRules true
run_cmd audit ``Locals.reading [] true
run_cmd audit ``Locals.Body.cons [``Rel.enter,``Rel.seed] true
run_cmd audit ``Locals.ordered [``Locals.reading,``Locals.Body.cons,``Prefix.under] true
run_cmd audit ``Locals.blockStep (inlineRules ++ orderedRules) true
run_cmd audit ``Lets.embedded ([``Receiver.compile,``Locals.blockStep] ++ inlineRules)
run_cmd audit ``Lets.controls
run_cmd audit ``Lets.examples ([``Locals.blockStep,``Receiver.recursive,``Strict.call] ++
  inlineRules ++ orderedRules)
run_cmd audit ``Lets.order
run_cmd audit ``Lets.budget [``Strict.no_gap]

#print axioms deriveShared
#print axioms Locals.reading
#print axioms Locals.Body.cons
#print axioms Locals.ordered
#print axioms Locals.blockStep
#print axioms Lets.embedded
#print axioms Lets.controls
#print axioms Lets.examples
#print axioms Lets.order
#print axioms Lets.budget
