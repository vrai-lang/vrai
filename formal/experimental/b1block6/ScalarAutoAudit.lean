import ScalarRoutes
import ExportControls
import B0V1Inventory

open Lean B1.V1 F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def checkProof (root : Name) (required : List Name := []) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for name in required do
    unless nodes.contains name do throwError "missing {name} in {root}"
  for name in [``Receiver.atSite,``Receiver.stageFirst,``Receiver.Staged,``Receiver.Written,
      ``Receiver.locate,``Receiver.invoke,``Receiver.Derives.add,``Receiver.Derives.sub,
      ``Leaf.Valid.compile,``Leaf.Covered,``Pass.Source.buildLeaves,``Receiver.ordered,
      ``Leaf.root,`F0029.Machine.readSource,`F0029.Machine.produce] do
    if nodes.contains name then throwError "unexpected {name} in {root}"
  if root != ``Receiver.residual && root != ``Receiver.Nested.Routes.exclusions then
    for name in [``Receiver.supported,``Receiver.statementFree,``Receiver.residual] do
      if nodes.contains name then throwError "historical coverage {name} in {root}"
  for (m,_) in ← imports env root do
    if [``Receiver.recursive,``Receiver.compile].contains root &&
        [`ScalarCoverage,`ScalarResidual].contains m then
      throwError "coverage import {m} in {root}"
    if [`LeafGraphs,`PassGraph,`ChainGraphs,`ScalarSelection,`ScalarSamples,`PourGraph,
        `PourCalls,`PourResults,`PourAssignments,`PourIdentity,`PourControls,
        `ReceiverMethod,`ReceiverLet,`CallControls,`FieldControls].contains m then
      throwError "site dependency {m} in {root}"
    if (`B1.V1.Receiver.Batch).isPrefixOf root &&
        [`NestedGraph,`NestedAutomatic,`NestedControls,`ScalarRoutes].contains m then
      throwError "cross-fixture dependency {m} in {root}"

private def rules : List Name :=
  [``Receiver.Prefix.select,``Pass.Source.lookup,``Pass.Built.lookup,``Pass.prices,
    ``Receiver.ReadAt.call,``Receiver.invokeAt,``Receiver.arguments,``Receiver.callEvidence,
    ``Receiver.Rel.staged,``Receiver.Scope.hidden,``Receiver.callAt,``Receiver.Free.Compiled.run,``Strict.call,
    ``Strict.reached_fault,``Receiver.Derives.project,``Receiver.Derives.flat,
    ``Receiver.ReadAt.negate,``Receiver.ReadAt.compare,``Receiver.Locals.blockStep,
    ``Receiver.Locals.ordered,``Receiver.Locals.Body.cons,``Receiver.Locals.Steps.actual,
    ``Receiver.ReadAt.conditional,``Receiver.ReadAt.shared,``Receiver.deriveShared,``Flat.single,
    ``F0029.Raw.Checked.bind,``Flat.select_runs,
    ``Receiver.ReadAt.arithmetic,``Receiver.ReadAt.less,``Receiver.Result.add,``Receiver.Result.sub]

private def application : List Name :=
  [``Receiver.compile,``Receiver.recursive,``Receiver.Prefix.full,``Receiver.Free.finish,
    ``Pass.finish,``Receiver.Free.entries,``Strict.root_room,``Receiver.extend,
    ``Receiver.Nested.readings,``Receiver.Nested.original,``F0029.Machine.ValueIn.complete] ++ rules

private def probes := [``Receiver.Nested.automatic,``Receiver.Nested.Generated.project] ++ application

run_cmd checkProof ``Receiver.Prefix.select [``Pass.Source.lookup,``Pass.Built.lookup,``Pass.prices]
run_cmd checkProof ``Receiver.recursive rules
run_cmd checkProof ``Receiver.compile (``Receiver.recursive :: rules)
run_cmd checkProof ``Receiver.Nested.automatic application
run_cmd checkProof ``Receiver.Nested.Generated.project
run_cmd checkProof ``Receiver.Nested.wrongPrefix
run_cmd checkProof ``Receiver.Nested.identity
run_cmd checkProof ``Receiver.Nested.order probes
run_cmd checkProof ``Receiver.Nested.staged probes
run_cmd checkProof ``Receiver.Nested.masked probes
run_cmd checkProof ``Receiver.Nested.reached probes
run_cmd checkProof ``Receiver.Nested.comparison probes
run_cmd checkProof ``Receiver.Nested.budgets (``Strict.no_gap :: probes)

run_cmd checkProof ``Receiver.residual
run_cmd checkProof ``Receiver.Nested.Routes.routes application
run_cmd checkProof ``Receiver.Nested.Routes.exclusions [``Strict.no_gap]

private def batch : List Name :=
  [``Receiver.compile,``Receiver.recursive,``Receiver.Prefix.full,``Receiver.Free.finish,
    ``Pass.finish,``Receiver.Free.entries,``Strict.root_room,``Receiver.extend,
    ``Receiver.Batch.walk,``Receiver.Batch.Binding.prove,
    ``Receiver.Batch.Site.Paid.emit,``Receiver.Batch.Exports.input,``B1.V1.crossing,
    ``F0029.Machine.ValueIn.complete] ++ rules

run_cmd checkProof ``Receiver.Batch.Exports.original batch
run_cmd checkProof ``Receiver.Batch.Exports.changed batch
run_cmd checkProof ``Receiver.Batch.Exports.identity
run_cmd checkProof ``Receiver.Batch.Exports.discriminate

#print axioms Receiver.Batch.Exports.original
#print axioms Receiver.Batch.Exports.changed
#print axioms Receiver.Batch.Exports.identity
#print axioms Receiver.Batch.Exports.discriminate
#print axioms Receiver.residual
#print axioms Receiver.Nested.Routes.routes
#print axioms Receiver.Nested.Routes.exclusions
#print axioms Receiver.Prefix.select
#print axioms Receiver.recursive
#print axioms Receiver.compile
#print axioms Receiver.Nested.automatic
#print axioms Receiver.Nested.Generated.project
#print axioms Receiver.Nested.wrongPrefix
#print axioms Receiver.Nested.identity
#print axioms Receiver.Nested.order
#print axioms Receiver.Nested.staged
#print axioms Receiver.Nested.masked
#print axioms Receiver.Nested.reached
#print axioms Receiver.Nested.comparison
#print axioms Receiver.Nested.budgets
