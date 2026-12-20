import SpecializationGeneralBoundKeys
import SpecializationGeneralCatalog
import SpecializationGeneralRegistry
import SpecializationGeneralArguments
import SpecializationGeneralCache
import SpecializationGeneralEnsure
import SpecializationGeneralPlan
import SpecializationGeneralQueue
import SpecializationGeneralExecute
import SpecializationGeneralWork
import SpecializationGeneralDrain
import SpecializationGeneralAgreement
import SpecializationGeneralDerive
import SpecializationGeneralValidate
import SpecializationGeneralCapacity
import SpecializationGeneralFresh
import SpecializationGeneralExamples
import SpecializationGeneralRaw
import SpecializationGeneralDomains
import Lean.Util.CollectAxioms
import Lean.Elab.Command

namespace Independence.General

open Lean Elab Command in
run_cmd do
  for decl in [``endpoint,
               ``Tables.write,
               ``Tables.current,
               ``BoundRead.keep,
               ``Regression.sharedKey,
               ``Catalog.Well.resolved,
               ``Catalog.unitAt,
               ``Catalog.Well.present,
               ``Catalog.Well.declarations,
               ``Builtins.ground,
               ``lookupT,
               ``resolve,
               ``Tables.shown,
               ``allocName,
               ``freshAlloc,
               ``Ready.hit,
               ``Ready.miss,
               ``Job.check,
               ``stamp,
               ``matched,
               ``ensure,
               ``Plan.Sound.add,
               ``Inputs.planned,
               ``Inputs.job,
               ``Book.append,
               ``Realizes.extend,
               ``enqueue,
               ``Inputs.queue,
               ``bindLoop,
               ``Job.define,
               ``CheckedBody.execute,
               ``recordOne,
               ``work,
               ``Selectors.work,
               ``production,
               ``Work.rounds,
               ``Work.finish,
               ``Selectors.check,
               ``Selectors.exhausted,
               ``Call.reads.alias,
               ``Selectors.shared,
               ``Selectors.independent,
               ``Selectors.observations,
               ``Selectors.comparison,
               ``Infer.derives,
               ``Infer.coversAll_sound,
               ``Infer.method_sound,
               ``Infer.owners_sound,
               ``Infer.endpointOK_sound,
               ``Infer.call_sound,
               ``Infer.sound,
               ``Inputs.keys,
               ``Inputs.sameRounds,
               ``Infer.certify,
               ``Accepted.room,
               ``Accepted.records,
               ``Accepted.observations,
               ``Fresh.accepted,
               ``Fresh.counts,
               ``Fresh.reject,
               ``Call.reads.noWrite,
               ``Inputs.cached,
               ``Inputs.origins,
               ``Work.frame,
               ``Selectors.origins,
               ``Origins.read,
               ``literalBound,
               ``exclusiveBounds,
               ``literalRange,
               ``Accepted.domain,
               ``Accepted.domainObservations,
               ``Fresh.roles,
               ``Fresh.lowerComparison] do
    let axioms ← collectAxioms decl
    unless axioms.all (fun a => [``propext, ``Classical.choice, ``Quot.sound].contains a) do
      throwError "unexpected axioms for {decl}: {axioms}"

#print axioms endpoint
#print axioms Tables.write
#print axioms Tables.current
#print axioms BoundRead.keep
#print axioms Regression.sharedKey
#print axioms Catalog.Well.resolved
#print axioms Catalog.unitAt
#print axioms Catalog.Well.present
#print axioms Catalog.Well.declarations
#print axioms Builtins.ground
#print axioms lookupT
#print axioms resolve
#print axioms Tables.shown
#print axioms allocName
#print axioms freshAlloc
#print axioms Ready.hit
#print axioms Ready.miss
#print axioms Job.check
#print axioms stamp
#print axioms matched
#print axioms ensure
#print axioms Plan.Sound.add
#print axioms Inputs.planned
#print axioms Inputs.job
#print axioms Book.append
#print axioms Realizes.extend
#print axioms enqueue
#print axioms Inputs.queue
#print axioms bindLoop
#print axioms Job.define
#print axioms CheckedBody.execute
#print axioms recordOne
#print axioms work
#print axioms Selectors.work
#print axioms production
#print axioms Work.rounds
#print axioms Work.finish
#print axioms Selectors.check
#print axioms Selectors.exhausted
#print axioms Call.reads.alias
#print axioms Selectors.shared
#print axioms Selectors.independent
#print axioms Selectors.observations
#print axioms Selectors.comparison
#print axioms Infer.derives
#print axioms Infer.coversAll_sound
#print axioms Infer.method_sound
#print axioms Infer.owners_sound
#print axioms Infer.endpointOK_sound
#print axioms Infer.call_sound
#print axioms Infer.sound
#print axioms Inputs.keys
#print axioms Inputs.sameRounds
#print axioms Infer.certify
#print axioms Accepted.room
#print axioms Accepted.records
#print axioms Accepted.observations
#print axioms Fresh.accepted
#print axioms Fresh.counts
#print axioms Fresh.reject
#print axioms Call.reads.noWrite
#print axioms Inputs.cached
#print axioms Inputs.origins
#print axioms Work.frame
#print axioms Selectors.origins
#print axioms Origins.read
#print axioms literalBound
#print axioms exclusiveBounds
#print axioms literalRange
#print axioms Accepted.domain
#print axioms Accepted.domainObservations
#print axioms Fresh.roles
#print axioms Fresh.lowerComparison

end Independence.General
