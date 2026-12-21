import ProductionReplay
import PredicateAudit

namespace B1.V1.Production.Audit
open Lean F0029.B0.V1.Inventory
set_option maxHeartbeats 64000000

def requests := [``LoadProof.close,``LoadProof.Requests.atIndex,``SetupProof.link,
  ``unchanged,``inputs,``Methods.resolve,``Methods.Resolved.lookup,``requested,``origins,``ordered,
  ``F0029.Machine.resolveInput,``F0029.Machine.resolveSingle,``F0029.Machine.genericPrefix,
  ``F0029.Machine.Program.position,``SourceSem.preds,``observations] ++ Methods.Audit.path

def built := [``plan,``Plan.derivation,``Plan.equations,``globalsTyped,``Pass.Built.lookup,
  ``Receiver.Free.Compiled.infer,``methods,``namedTyped,``intervalTyped,``packTyped,
  ``F0029.Machine.produce_complete,``F0029.Machine.Checked.load_eq,``F0029.Machine.Checked.initial,
  ``F0029.Machine.Checked.successors,``F0029.Machine.Checked.observations,``Plan.crossed] ++ requests

def verify (root : Name) (required : List Name) (generic := true) (bridge := false) :
    Inspect Unit := do
  requireClean root root.toString
  let env ← getEnv
  let used ← constants env root
  for n in required do
    unless used.contains n do throwError "missing {n} at {root}"
  for n in [`sorryAx,`B1.Named.check,`B1.V1.Leaf.Covered,`B1.V1.Receiver.Batch.walk,
      ``Actions.Exports.frame,``Actions.Exports.replay,``Methods.Exports.complete,
      ``Controls.errors,``Controls.identity,``Exports.tables,``Exports.slots,``Exports.errors,
      `SourceSem.checkSafe,`SourceSem.checkReplay] do
    if used.contains n then throwError "unexpected {n} at {root}"
  for (m,_) in ← imports env root do
    if !bridge && m.toString.startsWith "B1Bridge" then throwError "unexpected {m} at {root}"
    if generic && [`ActionExports,`ActionReplay,`PredicateExports,`PredicateControls,
        `ProductionExports,`ProductionControls,`ProductionReplay,`B1SetupControls,
        `B1PreControls,`B1LoadControls,`B1BridgeExamples,`B1BridgeControls].contains m then
      throwError "unexpected sample module {m} at {root}"

run_cmd verify ``plan requests
run_cmd verify ``produce built
run_cmd verify ``classified (``produce :: ``classify_iff :: built)
run_cmd verify ``Exports.complete (``Actions.Exports.formed :: ``produce :: built) false

#print axioms plan
#print axioms observations
#print axioms globalsTyped
#print axioms checks
#print axioms Plan.derivation
#print axioms Plan.equations
#print axioms produce
#print axioms classified
#print axioms Exports.complete
#print axioms Controls.both
#print axioms Controls.identity
#print axioms Controls.errors
#print axioms Exports.tables
#print axioms Exports.slots
#print axioms Exports.errors
#print axioms Exports.startRows
end B1.V1.Production.Audit
