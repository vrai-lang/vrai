import ReadBackPaths

namespace F0029.RustSearch.ReadBack.Tests
open Pipeline
open SourceSem.Outcome

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 12000000
set_option pp.maxSteps 36

/-- All three checkers consume the same rows. Sorting is confined to
    the lookup tree used by the projected core. -/
def indexRows (p : Packet) (xs : List SpockIR.Val) :=
  Tree.ofList (RustSearch.ordered (coreRows p.program xs))

def cover := raw tail.answer
def sourceCover := good.a.initial :: good.a.more
def tree := indexRows tail cover

theorem capturedCover :
    tail.answer = .closure cover ∧ cover ≠ [] ∧ cover.Nodup ∧
    cover.length = tail.distinct ∧ tail.distinct = 13 ∧
    readRows tail good.a.layout good.a.tags cover = some sourceCover ∧
    Aligned good.a cover (coreRows tail.program cover) sourceCover ∧
    tree.toList.Perm (coreRows tail.program cover) :=
  ⟨tailRows.1,by decide +kernel,tailRows.2.2.1,by decide +kernel,by decide +kernel,
    good.a.mapped,good.a.aligned,by decide +kernel⟩

theorem checkedIR : CertifiedRun.cover good.a.ir cover = .ok () := by kernel_rfl

theorem directClosure : CertifiedRun.CoverOK good.a.ir cover ∧
    (∀ x, Lowering.IRReach good.a.ir x → x ∈ cover) ∧
    Lowering.IRSafe good.a.ir ∧ SafeC good.prod := by
  have c := CertifiedRun.cover_ok checkedIR
  have ir := CertifiedRun.safe c
  exact ⟨c,ir.1,ir.2,Lowering.checkLowering_sound tailTranslated.lowered ir.2⟩

theorem projectedClosure : Finite.Certified good.e.core (.closure tree) :=
  Finite.certify good.e.core _ good.e.ready (by decide +kernel)

theorem checkedSource : SourceSem.checkSafe tail.graph tail.id.model sourceCover = true := by
  decide +kernel

theorem byClosure :
    SourceSem.Domain.FiniteClaim limits tail.graph tail.id.model tail.options ∧
    SourceSem.Outcome.Agrees tail.graph tail.id.model TailTranslation.src.1 :=
  source_closure (call := tail.call) tailAgreement.unrecorded tailProjection.original (by decide +kernel) checkedSource

end F0029.RustSearch.ReadBack.Tests
