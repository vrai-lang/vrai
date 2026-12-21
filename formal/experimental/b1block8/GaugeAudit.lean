import GaugeCross
import B0V1Inventory

open Lean B1.V1 B1.V1.Receiver F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def audit (root : Name) (required : List Name) (lower := false) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for n in required do
    unless nodes.contains n do throwError "missing {n} in {root}"
  for n in [``Leaf.Covered,``Leaf.Valid.compile,``Pass.Source.buildLeaves,``Pass.Built.compile,
      ``Receiver.ordered,``Receiver.invoke,``Receiver.atSite,``Gauge.identity,``Gauge.wrongPrefix,
      `F0029.Machine.readSource,`F0029.Machine.produce] do
    if nodes.contains n then throwError "unexpected {n} in {root}"
  if lower && nodes.contains ``Free.compileAt then throwError "circular dependency in {root}"
  for (m,_) in ← imports env root do
    if lower && [`FreeBody,`FreeDeclaration,`FreePass].contains m then
      throwError "compiler imports {m} in {root}"
    if [`ScalarCoverage,`ScalarResidual,`NestedGraph,`ExportApply,`BlockExport,`TallyExport,
        `ScalarSamples,`ReceiverMethod,`PourCalls,`CallControls].contains m then
      throwError "fixture or historical coverage from {m} in {root}"

private def caller := [``Receiver.callAt,``Receiver.arguments,``Receiver.callEvidence,
  ``Free.Compiled.run,``Free.Compiled.evidence,``Free.Compiled.hit,``Strict.call,``Strict.reached_fault]

private def bodies := [``Free.entries,``Free.compileAt,``Free.body,``Parameters.typed,
  ``Receiver.recursive,``Prefix.select,``Pass.Built.lookup,``Pass.Source.lookup,``Locals.ordered,
  ``F0029.Machine.scopedValue,``SourceSem.evalBlock] ++ caller

private def finished := [``Free.finish,``Free.All.compile,``Pass.finish,``Pass.walk,
  ``Pass.Built.reorder] ++ bodies

private def application := [``Gauge.call,``Batch.walk,``Free.invoke,``Receiver.invokeAt,
  ``Receiver.compile,``Schema.start,``Scope.initial,``F0029.Machine.applyFn,
  ``F0029.Machine.ValueIn.complete] ++ finished

run_cmd audit ``Receiver.callAt caller true
run_cmd audit ``Receiver.recursive (``Prefix.select :: caller) true
run_cmd audit ``Free.finish finished
run_cmd audit ``Free.invoke (``Receiver.recursive :: caller)
run_cmd audit ``Gauge.call application
run_cmd audit ``Gauge.outcomes application
run_cmd audit ``Gauge.declaration (``Free.listed :: application)
run_cmd audit ``Gauge.isolation (``Gauge.declaration :: ``Free.listed :: application)
run_cmd audit ``Gauge.crossed (``Free.listed :: application)
run_cmd requireClean ``Gauge.wrongPrefix "gauge-prefix"
run_cmd requireClean ``Gauge.identity "gauge-spans"
run_cmd requireClean ``Gauge.gaps "gauge-gaps"

#print axioms Receiver.callAt
#print axioms Receiver.recursive
#print axioms Free.finish
#print axioms Free.listed
#print axioms Free.invoke
#print axioms Gauge.call
#print axioms Gauge.outcomes
#print axioms Gauge.declaration
#print axioms Gauge.isolation
#print axioms Gauge.crossed
#print axioms Gauge.wrongPrefix
#print axioms Gauge.identity
#print axioms Gauge.gaps
