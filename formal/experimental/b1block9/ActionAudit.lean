import ActionExercise
import B0V1Inventory

open Lean B1.V1 B1.V1.Receiver F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

private def audit (root : Name) (required : List Name) (generic := true) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let nodes ← constants env root
  for n in required do
    unless nodes.contains n do throwError "missing {n} in {root}"
  for n in [``Leaf.Covered,``Leaf.Valid.compile,``Batch.walk,``Gauge.call,``Gauge.outcomes,
      `F0029.Machine.readSource,`F0029.Machine.produce,`sorryAx] do
    if nodes.contains n then throwError "unexpected {n} in {root}"
  if generic then
    for (m,_) in ← imports env root do
      if [`ExportWalk,`GaugeExport,`ActionControls,`ActionExercise,`B1SetupControls,
          `ScalarCoverage,`ScalarSamples,`TallyExport,`PourCalls].contains m then
        throwError "test dependency {m} in {root}"

private def start := [``SetupProof.production,``Free.entries,``Free.All.compile,``Free.compileAt,
  ``Prefix.full,``Pass.finish,``Pass.Built.reorder]

private def loop := [``Actions.noDraw,``Actions.scalar,``Runtime.seed,``Runtime.enter,
  ``Prefix.under,``Receiver.compile,``F0029.Machine.statements,``SourceSem.runBlockWith]

private def fallbackDeps := [``Actions.Records,``Actions.fallback,``F0029.Machine.stateValue,
  ``F0029.Machine.walk,``F0029.Machine.record,``F0029.Machine.Body,``SourceSem.run]

private def branches := [``Actions.sequence,``Actions.reading,``Actions.statements,``Actions.child,``Actions.choices,``Actions.Agrees.join,
  ``SourceSem.Run.concat,``F0029.Machine.Step.run,``F0029.Machine.pack] ++ loop ++ fallbackDeps

run_cmd audit ``Actions.production start
run_cmd audit ``Actions.statements loop
run_cmd audit ``Actions.walk branches
run_cmd audit ``Actions.nextBody ([``Actions.walk,``Actions.rootRoom,``SourceSem.runBody] ++ branches)
run_cmd audit ``Actions.initBody ([``Actions.child,``Actions.rootRoom,``SourceSem.runBody] ++ fallbackDeps)
run_cmd audit ``Actions.Controls.composed ([``Actions.production,``Actions.walk] ++ start ++ branches) false

#print axioms Actions.production
#print axioms Actions.statements
#print axioms Actions.walk
#print axioms Actions.initBody
#print axioms Actions.nextBody
#print axioms Actions.Controls.composed
#print axioms Actions.Controls.singleton
#print axioms Actions.Controls.ordered
#print axioms Actions.Controls.disabled_and_fault
#print axioms Actions.Controls.static
#print axioms Actions.Controls.gaps
#print axioms Actions.Controls.no_receiver
