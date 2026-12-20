import ReadBackLink
import ReadBackSubstitute

namespace F0029.RustSearch.ReadBack.Live
open Pipeline SourceSem.EffectLink
open scoped Views
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 16000000

def matchesWorld (z : Views.Point) : Bool :=
  match dec (decInt "Tail" "last") z.2 with
  | none => false
  | some w =>
    let os := model.labels.flatMap fun k => outs SourceSem.EffectLink.tail k w
    inBox w && decide (enc tailV w = z.2) && os.all isOk &&
      decide (os.map (fun o => enc tailV (okState w o)) = view.images z.1)

theorem substitution : Substitution view where
  selection := tailInput.model
  handler := tailInput.handler
  closed := boxClosed_true
  correspondence := by
    rw [tailInput.model]
    exact tailCorresponds_true
  rows := by
    have worlds : view.pairs.all matchesWorld = true := by decide +kernel
    intro z h
    have rel := List.all_eq_true.mp worlds _ h
    unfold matchesWorld at rel
    split at rel
    · contradiction
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at rel
      exact ⟨_,inBox_mem rel.1.1.1,rel.1.1.2,rel.1.2,rel.2⟩

def tree := Tree.ofList (RustSearch.ordered (coreRows tail.program rows))

theorem closure : Closure view rows images := by
  have check : CertifiedRun.cover view.a.ir rows = .ok () := by kernel_rfl
  have ok := CertifiedRun.cover_ok check
  have safe := CertifiedRun.safe ok
  exact ⟨by decide +kernel, by decide +kernel, by decide +kernel, view.a.mapped,
    view.a.aligned, view.finish (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel), substitution, ok, safe.1, safe.2,
    Lowering.checkLowering_sound linked.translation.lowered safe.2,
    ⟨tree, by decide +kernel, Finite.certify _ _ view.e.ready (by decide +kernel)⟩,
    by decide +kernel⟩

def receipt : _root_.Scope.Receipt SourceSem.Val := ⟨binding, .closure images⟩

theorem keyed : KeyedReceipt tail tailWire.2 (.closure rows.length) receipt := by
  refine ⟨view, ⟨linked⟩, ?_⟩
  have exactRows : tail.answer = .closure rows := by kernel_rfl
  rw [exactRows]
  exact .closure closure

end F0029.RustSearch.ReadBack.Live
