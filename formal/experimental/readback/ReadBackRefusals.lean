import ReadBackInventoryControls
import ReadBackReplay
import ReadBackTransfer
import ReadBackTranslationControls
import ReadBackFlowControls

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 18000000
set_option pp.maxSteps 38

/-- The program and captured rows stay fixed when crossing a binding.
    Separately change just the destination key in the executed program. -/
theorem rejectCrossing :
    (dispatch tail).isSome ∧ (dispatch zero).isSome ∧
    dispatch (rebind tail "Zero") = none ∧ dispatch (rebind zero "Tail") = none ∧
    dispatch (damaged tail .cross) = none ∧ dispatch (damaged zero .cross) = none := by
  decide +kernel

open SourceSem.EffectLink in
/-- Keep the domain, source encoding and all the initial data fixed.
    Substitute only the operation semantics in the first comparison. -/
theorem rejectOtherHandler :
    ∃ w ∈ box, enc tailV w = good.a.initial ∧
      let os := model.labels.flatMap fun k => outs SourceSem.EffectLink.zero k w
      os.all isOk = true ∧ os.map (fun o => enc tailV (okState w o)) ≠ good.images good.a.first := by
  exact ⟨(dec (decInt "Tail" "last") good.a.initial).get (by decide +kernel),
    inBox_mem (by decide +kernel),by decide +kernel⟩

/-- The edited last operation is legal at admission. Initialization and
    every retained row still agree. The first transition no longer does. -/
def editedTail : Views (alter tail "Tail" "last") :=
  ⟨(admit _).get (by decide +kernel),good.e,good.prod⟩

def editedZero : Views (alter zero "Zero" "last") :=
  ⟨(admit _).get (by decide +kernel),bad.e,bad.prod⟩

theorem rejectTransition :
    editedTail.Init ∧ editedTail.pairs = good.pairs ∧
    (editedTail.a.ir.successors good.a.first).toOption ≠ some (good.outputs good.a.first) ∧
    (editedTail.a.ir.successors good.a.first).toOption.isSome ∧
    editedTail.check good.a.first good.a.initial true = false ∧
    editedZero.Init ∧ editedZero.pairs = bad.pairs ∧
    (editedZero.a.ir.successors bad.a.first).toOption ≠ some (bad.outputs bad.a.first) ∧
    (editedZero.a.ir.successors bad.a.first).toOption.isSome ∧
    editedZero.check bad.a.first bad.a.initial true = false ∧
    replayB editedZero.a.ir 0 zeroIRRows = false := by
  decide +kernel

theorem rejectChangedCover :
    CertifiedRun.cover editedTail.a.ir cover = .error "cover not closed" := by
  kernel_rfl

/-- Keep the initial row. Each verifier must detect the missing successor,
    independently of the distinct count in the outer packet. -/
theorem rejectOmission :
    CertifiedRun.cover good.a.ir cover.dropLast = .error "cover not closed" ∧
    Finite.accepts good.e.core (.closure (indexRows tail cover.dropLast)) = false ∧
    readRows tail good.a.layout good.a.tags cover.dropLast = some sourceCover.dropLast ∧
    SourceSem.checkSafe tail.graph tail.id.model sourceCover.dropLast = false := by
  exact ⟨by kernel_rfl,by decide +kernel⟩

open ZeroTranslation in
/-- Both real packets are singletons. At the alignment boundary exercise
    two occurrences of the same resolved predicate, with distinct physical
    slots. Reverse only the effective requests, leaving both claims fixed. -/
private def twice (flip : Bool) (i : Nat) : Bool :=
  let q := zero.requests.head?.get (by decide +kernel)
  let rs := [q,{q with position := 1, occurrence := 1}]
  let ir := zero.program
  let pkt := {zero with requests := if flip then rs.reverse else rs
                        program := {ir with model := {ir.model with
                          invariants := ir.model.invariants ++ ir.model.invariants}}}
  let binding := {src.1 with invariants := [zeroOcc,{zeroOcc with index := 1}]
                             slots := [.request 0,.request 1]}
  (alignOne pkt st binding src.2 i i ref {published.val.claim with slot := i}).isOk

open ZeroTranslation in
theorem rejectReordering :
    twice false 0 = true ∧ twice false 1 = true ∧
    twice true 0 = false ∧ twice true 1 = false := by
  simp -zeta only [twice,alignOne,resolved.property]
  exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩

theorem rejectTrace :
    replayB bad.a.ir 0 zeroIRRows.reverse = false ∧
    replayB bad.a.ir 0 zeroIRRows.dropLast = false ∧
    SourceSem.checkReported zero.graph zero.id.model zeroSourceRows.reverse (.predicateFalse 0) = false ∧
    SourceSem.checkReported zero.graph zero.id.model zeroSourceRows.dropLast (.predicateFalse 0) = false := by
  decide +kernel

theorem rejectDiagnosis :
    replayB bad.a.ir 1 zeroIRRows = false ∧
    Witness.replayNamedInvC bad.prod zeroCoreTrace 1 = false ∧
    Finite.accepts bad.e.core (.failure (.invariant 1 0 "State" "read_back") zeroCoreTrace) = false ∧
    Finite.accepts bad.e.core (.failure (.invariant 0 1 "State" "read_back") zeroCoreTrace) = false ∧
    Finite.accepts bad.e.core (.failure (.invariant 0 0 "State" "next") zeroCoreTrace) = false ∧
    [SourceSem.Failure.predicateFalse 1,.predicateFault 0,.stepFault,.deadlock].all
      (fun f => !SourceSem.checkReported zero.graph zero.id.model zeroSourceRows f) = true := by
  decide +kernel

run_cmd do
  audit [``rejectCrossing, ``rejectOtherHandler, ``rejectTransition, ``rejectChangedCover,
    ``rejectOmission, ``rejectReordering, ``rejectTrace, ``rejectDiagnosis]
  IO.println "PASS keyed refusals on both retained outcomes, no issuance"

end F0029.RustSearch.ReadBack.Tests
