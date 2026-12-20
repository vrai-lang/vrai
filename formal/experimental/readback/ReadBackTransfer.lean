import ReadBackClosure
import ReadBackSubstitute

namespace F0029.RustSearch.ReadBack.Tests
open SourceSem.EffectLink

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
set_option pp.maxSteps 40

/-- Compare the CL-531 encoding and the exact ordered Composed outcomes
    against the source images of the packet. Neither cover membership
    nor the result of the closure check supplies the invariant here. -/
def matchesWorld (z : Views.Point) : Bool :=
  match dec (decInt "Tail" "last") z.2 with
  | none => false
  | some w =>
    let os := model.labels.flatMap fun k => outs SourceSem.EffectLink.tail k w
    inBox w && decide (enc tailV w = z.2) && os.all isOk &&
      decide (os.map (fun o => enc tailV (okState w o)) = good.images z.1)

theorem worlds : good.pairs.all matchesWorld = true := by decide +kernel

theorem matched {z} (h : z ∈ good.pairs) :
    ∃ w ∈ box, enc tailV w = z.2 ∧
      let os := model.labels.flatMap fun k => outs SourceSem.EffectLink.tail k w
      os.all isOk = true ∧ os.map (fun o => enc tailV (okState w o)) = good.images z.1 := by
  have rel := List.all_eq_true.mp worlds _ h
  unfold matchesWorld at rel
  split at rel
  · contradiction
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at rel
    exact ⟨_,inBox_mem rel.1.1.1,rel.1.1.2,rel.1.2,rel.2⟩

/-- Substitution, independently of the check on the 13 rows. The CL-531
    proof uses a simulation, a reference invariant and a domain that
    includes worlds where read-back is false. Transport by exact graph
    and selection equality, with the original scope and checker. -/
theorem bySubstitution :
    SourceSem.Domain.FiniteClaim limits tail.graph tail.id.model tail.options := by
  apply SourceSem.Domain.finite_claim _ _ tailAgreement.unrecorded
    (_root_.Scope.bound_inScope tailProjection.original)
  rw [tailInput.exactGraph,tailInput.model]
  exact tail_source_safe

theorem nontrivial : box.length = 256 ∧
    box.any (fun w => decide (w.1.got ≠ w.1.want)) = true := by decide +kernel

theorem tailSafety :
    Anchored good TailTranslation.src.1 ∧
    good.a.layout.handler = "Tail" ∧ good.a.tags.handlerId = 2 ∧
    good.Complete ∧ good.pairs.all matchesWorld = true ∧
    CertifiedRun.CoverOK good.a.ir cover ∧ Pipeline.Lowering.IRSafe good.a.ir ∧
    Pipeline.SafeC good.prod ∧ Finite.Certified good.e.core (.closure tree) ∧
    SourceSem.checkSafe tail.graph tail.id.model sourceCover = true ∧
    (∀ b, tailSpec.IsBehavior b → ReadsBack b) ∧
    SourceSem.Domain.FiniteClaim limits tail.graph tail.id.model tail.options :=
  ⟨anchoredTail,tailInput.handler,tailInput.tag,completeTail,worlds,directClosure.1,
    directClosure.2.2.1,directClosure.2.2.2,projectedClosure,checkedSource,
    tail_reads_back,bySubstitution⟩

run_cmd do
  audit [``capturedCover, ``checkedIR, ``directClosure, ``projectedClosure, ``checkedSource,
    ``byClosure, ``mem_reads_back, ``tail_sim, ``Composed.Prog.hsim_keyed,
    ``Composed.EModel.obs_subst_safety, ``tail_reads_back, ``boxClosed_true,
    ``tailCorresponds_true, ``SourceSem.EffectTransfer.transfer_safe, ``tail_source_safe,
    ``worlds, ``matched, ``nontrivial, ``bySubstitution, ``tailSafety]
  IO.println "PASS tail checked closure and handler substitution only, no issuance"

end F0029.RustSearch.ReadBack.Tests
