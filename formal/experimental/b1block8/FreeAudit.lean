import TallyControls
import B0V1Inventory

open Lean B1.V1 B1.V1.Receiver F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def audit (root : Name) (extra : List Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for n in [``Free.compileAt,``Free.body,``Leaf.scopedSignature,``Parameters.typed,
      ``Locals.ordered,``Locals.Steps.actual,``Locals.Body.cons,``Runtime.seed,``Runtime.enter,
      ``Receiver.recursive,``ReadAt.shared,``ReadAt.conditional,``ReadAt.call,
      ``Prefix.select,``Receiver.arguments,``Strict.call,``F0029.Machine.scopedValue,
      ``F0029.Machine.localBindings,``SourceSem.evalBlock] ++ extra do
    unless nodes.contains n do throwError "missing {n} in {root}"
  -- The existing call child still uses Leaf.Valid.compile for earlier helpers.
  -- Exclude the old worklist, receiver initialization and fixture conclusions.
  for n in [``Pass.Source.buildLeaves,``Receiver.ordered,``Schema.start,``Leaf.root,
      ``Tally.identity,``Tally.isolated,`F0029.Machine.produce] do
    if nodes.contains n then throwError "unexpected {n} in {root}"
  for (m,_) in ← imports env root do
    if [`ScalarCoverage,`ScalarResidual,`ScalarRoutes,`BlockExport,`NestedGraph,
        `LocalExamples,`ExportApply,`PourCalls,`ReceiverLet,`ScalarSamples].contains m then
      throwError "unexpected {m} in {root}"

run_cmd audit ``Free.compileAt []
run_cmd audit ``Tally.compiled [``Tally.original,``Pass.source,``Free.Compiled.infer,
  ``F0029.Machine.ValueIn.complete]
run_cmd audit ``Tally.outcomes [``Tally.compiled]
run_cmd requireClean ``Tally.identity "tally-identity"
run_cmd requireClean ``Tally.isolated "tally-isolated"
run_cmd requireClean ``Tally.exhausted "tally-exhausted"

#print axioms Free.compileAt
#print axioms Tally.compiled
#print axioms Tally.outcomes
#print axioms Tally.identity
#print axioms Tally.isolated
#print axioms Tally.exhausted
