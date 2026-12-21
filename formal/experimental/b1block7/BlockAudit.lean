import BlockChecks
import B0V1Inventory

open Lean B1.V1 B1.V1.Receiver B1.V1.Receiver.Batch F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

-- Look through proof bodies. Even the source projection must reach the
-- frozen compiler, without importing an earlier application or coverage.
private def application (root : Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for n in [``Meter.input,``walk,``Site.Paid.emit,``Binding.prove,``Receiver.compile,
      ``Receiver.Free.finish,``Receiver.Free.entries,``Receiver.recursive,
      ``Locals.blockStep,``Locals.ordered,``Locals.Body.cons,
      ``Locals.Steps.actual,``Rel.seed,``Rel.enter,``Prefix.under,``ReadAt.shared,
      ``Flat.single,``F0029.Raw.Checked.bind,``ReadAt.conditional,``Strict.call,
      ``Receiver.arguments,``Prefix.select,``F0029.Machine.ValueIn.complete] do
    unless nodes.contains n do throwError "missing {n} in {root}"
  for n in [``Receiver.supported,``Receiver.atSite,``Receiver.invoke,
      ``Leaf.Valid.compile,``Leaf.Covered,``Pass.Source.buildLeaves,``Receiver.ordered,
      ``Leaf.root,``Meter.oldRefusal,``Meter.routes,`F0029.Machine.produce] do
    if nodes.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ScalarCoverage,`ScalarResidual,`ScalarRoutes,`NestedGraph,`ExportApply,
        `LocalExamples,`ListExamples,`PourCalls,`ReceiverLet,`ScalarSamples].contains m then
      throwError "unexpected {m} in {root}"

run_cmd application ``Meter.verified
run_cmd application ``Meter.call
run_cmd requireClean ``Meter.identity "meter-identity"
run_cmd requireClean ``Meter.oldRefusal "meter-refusal"
run_cmd requireClean ``Meter.outcomes "meter-outcomes"
run_cmd requireClean ``Meter.budget "meter-budget"

#print axioms Meter.verified
#print axioms Meter.call
#print axioms Meter.identity
#print axioms Meter.oldRefusal
#print axioms Meter.outcomes
#print axioms Meter.budget
