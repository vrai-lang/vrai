import ActionPairAudit
import PredicateReplay

namespace B1.V1.Methods.Audit
open Lean F0029.B0.V1.Inventory

set_option maxHeartbeats 64000000

def direct := [``Actions.methods,``Actions.budget,``Strict.root_room,``Receiver.recursive,
  ``Receiver.Locals.ordered,``Receiver.Locals.Steps.actual,``F0029.Machine.scopedValue,
  ``F0029.Machine.resolveValue,``SourceSem.evalBlock,``F0029.Machine.Term.evalIn]

def path := [``available,``declaration,``loop,``byKind,``F0029.B0.methodStep,``extra,
  ``requestsPresent,``selectedEntries,``finish,``Actions.fromFrame,``Pass.remaining,
  ``F0029.Machine.resolveInline] ++ direct ++ Actions.Audit.path

run_cmd Actions.Audit.verify ``declaration direct
run_cmd Actions.Audit.verify ``Alarm.all (``available :: ``declaration :: direct)
run_cmd Actions.Audit.verify ``resolve path
run_cmd Actions.Audit.verify ``Resolved.table [``Sequence.keys,``Sequence.bodies,``Sequence.evidence]
run_cmd Actions.Audit.verify ``Resolved.lookup [``Sequence.lookup,``F0029.Machine.Program.lookup]
run_cmd Actions.Audit.verify ``Exports.every ([``Exports.constructed,``Exports.complete,``resolve,
  ``Resolved.table,``Resolved.lookup,``Actions.Exports.formed,``Actions.Exports.frame,``crossing] ++ path)

-- Keep both replay suites out of the proof. The generic proof cannot
-- depend on a sample, including through a transitive import.
run_cmd do
  let env ← getEnv
  for n in [``resolve,``Exports.every] do
    let deps ← constants env n
    for banned in [``Alarm.branches,``Alarm.skip,``Exports.bodies,``Exports.orders,``Exports.alarm,
        ``Actions.Exports.replay,``Actions.Exports.emitted,``F0029.Machine.resolveInput,
        ``F0029.Machine.Program.requests] do
      if deps.contains banned then throwError "unexpected {banned} at {n}"
  for (m,_) in ← imports env ``resolve do
    if [`PredicateControls,`ActionExports,`ActionReplay,`PredicateExports,`PredicateReplay].contains m then
      throwError "fixture module {m} at resolve"

#print axioms declaration
#print axioms Alarm.all
#print axioms Alarm.branches
#print axioms Alarm.skip
#print axioms loop
#print axioms requestsPresent
#print axioms Resolved.table
#print axioms Resolved.lookup
#print axioms resolve
#print axioms Exports.every
#print axioms Exports.orders
#print axioms Exports.bodies
#print axioms Exports.alarm

end B1.V1.Methods.Audit
