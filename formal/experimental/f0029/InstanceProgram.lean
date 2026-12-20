import InstanceMembers
import FamilyLookups

/- Check the entire production file, including unused definitions. The
same final state must supply the translator's action and state readers
and the recorded annotations used by the production expression reader. -/
namespace F0029.Instance.Run
open _root_.Surface Family.Decl Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

def program := (initialPart.join beforeStep).join (dispatch.join afterStep)

theorem order : ([initDecl] ++ prior) ++ ([next] ++ later) = methods := by kernel_rfl

theorem distinctSites : program.sites.Nodup := of_decide_eq_true (by kernel_rfl)

def predicted : Notes :=
  program.summary.get (by kernel_rfl) ⟨fun _ => none,fun _ => none,fun _ => none⟩

def finalState (l : Log) :=
  clearEffects (lowered idx (putLog declared l) header.init header.next header.invs)

theorem entryNotes : notes (capture declared) = ⟨fun _ => none,fun _ => none,fun _ => none⟩ := by
  have clear : declared.tyAt = {} ∧ declared.resAt = {} ∧ declared.patTy = {} := by
    unfold declared
    rw [Methods.frame,types.frame]
    exact ⟨by kernel_rfl,rfl,rfl⟩
  simp [notes,capture,clear.1,clear.2.1,clear.2.2,funext_iff]

theorem recorded : ∃ l,
    Accepted methods header initial declared (putLog declared l)
      (lowered idx (putLog declared l) header.init header.next header.invs) ∧
    notes l = predicted := by
  have empty : declared.refs = {} := by
    unfold declared
    rw [Methods.frame,types.frame]
    rfl
  have free : Free (capture declared) program.sites := by
    intro x _
    exact congrArg (fun book => book.ty x) entryNotes
  obtain ⟨last,visits,tracking,edges⟩ := program.recordings empty free distinctSites
  rw [order] at visits
  have named : header.tail ≠ .plain := by
    let flag : Frame.Tail → Bool := fun | .plain => false | _ => true
    have yes : flag header.tail = true := by kernel_rfl
    intro eq
    rw [eq] at yes
    contradiction
  have proof := accept tables start targets (by kernel_rfl) (by kernel_rfl) named
    visits _ edges methods.length (of_decide_eq_true (by kernel_rfl)) (by kernel_rfl)
  refine ⟨last,proof,?_⟩
  exact (tracking _ (Option.some_get (show program.summary.isSome = true by kernel_rfl)).symm).trans
    (congrArg _ entryNotes)

theorem completed : Completed := by
  obtain ⟨_,ok,_⟩ := recorded
  exact ⟨_,_,_,ok⟩

theorem behavior {u v} (ok : Accepted methods header initial declared u v) :
    Tr.behaviorOf (clearEffects v) = .ok (selectedBehavior header.init header.next initDecl next) := by
  have r := Family.readFrame (clearEffects v) frame
    ⟨header.carrier,header.labels,header.atomSpan⟩ (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
    ((congrArg Check.ResolvedModel.entries ok.model).trans (by kernel_rfl))
  have i : frame.init = header.init := by kernel_rfl
  have n : frame.next = header.next := by kernel_rfl
  rw [← i,← n]
  refine behavior_ok r (a := initDecl) (b := next) rfl ?_ ?_ ?_ ?_
  · rw [i]; exact (ok.resolution.reference header.init (.head _)).1.1
  · rw [n]; exact (ok.resolution.reference header.next (.tail _ (.head _))).1.1
  · rw [i]
    change v.fnDefs.get? _ = _
    rw [ok.defs,(tables.hit targets.init).2]
    kernel_rfl
  · rw [n]
    change v.fnDefs.get? _ = _
    rw [ok.defs,(tables.hit targets.next).2]
    kernel_rfl

theorem layout : Front.lay declared Front.layDepth (.def_ idx) =
    some checked.source.plan.state.core := by
  have same : declared.types = typed.types ∧ declared.opaqueTys = typed.opaqueTys := by
    unfold declared
    rw [Methods.frame]
    exact ⟨rfl,rfl⟩
  refine ((layout_eq same.1 same.2 Front.layDepth).1 (.def_ idx)).trans ?_
  kernel_rfl

def annotations := (refs header).foldl refer predicted

theorem annotated : ∃ st,
    Check.checkModelInfo subject.1 subject.2 true false =
      .ok ({invariants := frame.invs.map key,deadlock := frame.deadlock},st) ∧
    Tr.behaviorOf st = .ok (selectedBehavior header.init header.next initDecl next) ∧
    Tr.stateOf st = .ok (.def_ idx,checked.source.plan.state.core) ∧
    entriesAt st = annotations ∧ Ordinary st := by
  obtain ⟨l,ok,book⟩ := recorded
  refine ⟨finalState l,?_,behavior ok,state_ok l layout,?_,?_⟩
  · rw [checker,show frame.invs = header.invs by kernel_rfl,
      show frame.deadlock = header.deadlock by kernel_rfl]
    unfold Family.finish
    rw [ok.success]
    rfl
  · exact (lowered_notes declared l header idx).trans (congrArg ((refs header).foldl refer) book)
  · apply Ordinary.lower
    unfold declared
    rw [Methods.frame,types.frame]
    exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms annotated
run_cmd Induction.audit ``annotated
run_cmd Induction.audit ``completed
end F0029.Instance.Run
