import ActionPair
import B0V1Inventory

namespace B1.V1.Actions.Audit
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

-- Inspect the exported types separately. Records must occur in the
-- proof through assembled, but cannot remain an input at the roots.
run_cmd do
  for n in [``start,``transition,``roots,``fromFrame] do
    let info ← getConstInfo n
    if info.type.getUsedConstantsAsSet.contains ``Records then
      throwError "open Records premise at {n}"
  for n in [``Pair,``BuiltPair,``Start,``Transition,``Crossed] do
    if (← constants (← getEnv) n).contains ``Records then
      throwError "open Records premise under {n}"

def leaves := [``assembled,``Assembly.legal,``Assembly.shape,``Assembly.agreement,
  ``Assembly.execute,``Assembly.Plan.read,``Assembly.Plan.check,``children,``Receiver.compile,``Receiver.recursive,
  ``fallback,``F0029.Machine.stateValue,``F0029.Machine.Body,``SourceSem.runBody,
  ``declaration,``F0029.Machine.runBlock,``methods,``budget,``rootRoom]

def path := [``roots,``production,``Receiver.Free.entries,``SetupProof.production,``selected,
  ``start,``initialRead,``initBody,``transition,``nextRead,``nextBody,``walk,``choices,
  ``statements,``SourceSem.Run.concat,``F0029.Machine.Step.run] ++ leaves

def verify (root : Name) (required : List Name) : Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let used ← constants env root
  for n in required do
    unless used.contains n do throwError "missing {n} at {root}"
  -- recursive uses flat and project as base cases. Reject manual composition.
  for n in [`B1.V1.Receiver.Batch.walk,``Receiver.Derives.add,``Receiver.Derives.sub,
      `B1.V1.Assembly.fromDerives,`B1.V1.Leaf.Covered,
      `F0029.Machine.produce,`sorryAx] do
    if used.contains n then throwError "unexpected {n} at {root}"
  for (m,_) in ← imports env root do
    if [`B1RecordScalar,`B1RecordCases,`B1RecordJugs,`B1RecordMixed,`GaugeExport,
        `ExportWalk,`PourCalls,`ActionExercise,`ActionControls].contains m then
      throwError "test or obsolete adapter import {m} at {root}"

run_cmd verify ``start leaves
run_cmd verify ``transition leaves
run_cmd verify ``roots path
run_cmd verify ``fromFrame (``roots :: path)

#print axioms assembled
#print axioms otherMethod
#print axioms start
#print axioms transition
#print axioms roots
#print axioms fromFrame

end B1.V1.Actions.Audit
