import InstanceRangeSegment
import InstanceRangeMap
import InstanceRangeRecord

namespace F0029.Instance.Case
open _root_.Surface Family.Decl Family.Decl.Replay
open Pipeline.Surface.Tr.Fragment (Header headerKey headers bodyLoop leaveBody)
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def inside (h : Header) := enterBody nominal ownerId h atEntry
def initHead := (file.ast.items.flatMap headers)[0]'(of_decide_eq_true (by kernel_rfl))
theorem firstMethod : methods = initHead :: methods.tail := by kernel_rfl

theorem namesInside (h : Header) : Columns.Visible nominal (inside h) := by
  have scope := ready.scope.plain
  refine ⟨⟨scope.cur,scope.root,scope.subs,scope.structs,scope.types⟩,?_⟩
  intro x i read
  change atEntry.names.get? x = _
  rw [show atEntry.names = populated.names by kernel_rfl]
  exact visible.names x i read

theorem aliasInside (h : Header) : Ranges.Cached keyType (inside h) := by
  refine ⟨(namesInside h).toPlainScope,?_,?_,entry.2.2.1⟩
  · exact ⟨of_decide_eq_true (by kernel_rfl),of_decide_eq_true (by kernel_rfl),by kernel_rfl⟩
  · rw [show (inside h).names = book.names by kernel_rfl,types.lookup]
    kernel_rfl

attribute [local irreducible] Check.stepAt Check.stepBlockAt Check.exprAt Check.exprBodyAt

def initProof :
    Derivation (inside initHead) (headerKey initHead) (inside initHead).body.scopes
      (Check.stepBlockAt checkDepth initHead.2.body (.def_ ownerId)) := by
  have r : Root (inside initHead) :=
    ⟨requests.root.cur,requests.root.root,requests.root.uses,requests.root.record,
      requests.root.mono,by kernel_rfl,requests.root.dispatch⟩
  have layout : (inside initHead).types[ownerId]? = some ⟨record.name.text,.struct columns⟩ :=
    by kernel_rfl
  refine bodyStep (stateStep (Replay.record r (.inr rfl) (Columns.construct r
    (namesInside initHead) layout (by rw [ite_eq_right (by decide)]; kernel_rfl) ?_
      (Replay.complete (by kernel_rfl)))))
  refine Replay.field (out := {ty := .map keyType.target.type .int})
    ⟨"values",.map keyType.target.type (.range "0" "3")⟩ (by kernel_rfl) (by kernel_rfl)
    (Ranges.mapValue r ?_) ?_
  · refine Ranges.binder (out := {ty := .int,lit := some 1}) (aliasInside initHead) r
      (by kernel_rfl) (by kernel_rfl) ?_
    exact Ranges.integer r 1 _ _ _
  · exact assignInt r (by kernel_rfl) (by dsimp only; kernel_rfl) (by kernel_rfl) noFields

def initSegment : Segment nominal ownerId atEntry [initHead] :=
  Segment.action initHead (by kernel_rfl) rfl initProof

def initNotes :=
  (initSegment.summary.get (by kernel_rfl)) (notes (capture atEntry))

def initialSpans : Option (Span × Span × Span) := do
  let .mk [] (.mk (.struct _ [] [(_,some (.mk (.mapOf _ (.mk _ v)
    [.mk (.mk _ b) _ _]) m)),_] none) _) _ := initHead.2.body | none
  return (b,v,m)

theorem recordedMap :
    ∃ b v m, initialSpans = some (b,v,m) ∧
      initNotes.pat (Ranges.site b) = some keyType.target.type ∧
      initNotes.ty (Ranges.site v) = some .int ∧
      initNotes.ty (Ranges.site m) = some (.map keyType.target.type .int) ∧
      initNotes.ty (Ranges.site m) ≠ some (.map keyType.target.type valueRange.type) := by
  let pos := initialSpans.get (by kernel_rfl)
  refine ⟨pos.1,pos.2.1,pos.2.2,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_⟩
  rw [show initNotes.ty (Ranges.site pos.2.2) = some (.map keyType.target.type .int) by kernel_rfl]
  change some (Check.Ty.map _ .int) ≠ some (.map _ (.range _ _))
  simp

theorem initChecked :
    ∃ l, Visits nominal ownerId atEntry [initHead] (capture atEntry) l ∧
      notes l = initNotes ∧ Keeps l ∧ (∀ x, l.refs.getD x [] = []) ∧
      Check.defineCallables.run atEntry = (bodyLoop methods.tail []).run (putLog atEntry l) := by
  obtain ⟨l,v,t,keep,graph⟩ := visit initSegment (by kernel_rfl) (of_decide_eq_true (by kernel_rfl))
  refine ⟨l,v,t _ (by kernel_rfl),keep,?_,?_⟩
  · intro x
    rw [graph]
    change (if headerKey initHead = x then initProof.calls else []) = []
    split <;> kernel_rfl
  · have mem : initHead ∈ methods := by rw [firstMethod]; exact .head _
    rw [loop.1,firstMethod]
    cases v with
    | cons h rest =>
      cases rest
      rw [put_capture] at h
      rw [body_cons ready.scope (List.all_eq_true.mp ready.valid _ mem)
        (List.all_eq_true.mp ready.args _ mem) (ready.installed _ mem) h]
      have back : {leaveBody atEntry (putLog (inside initHead) l) with cur := 0} =
          putLog atEntry l := by kernel_rfl
      exact congrArg (fun st => (bodyLoop methods.tail []).run st) back

#print axioms recordedMap
#print axioms initChecked
run_cmd Induction.audit ``recordedMap
run_cmd Induction.audit ``initChecked
#print axioms initProof
run_cmd Induction.audit ``initProof
end F0029.Instance.Case
