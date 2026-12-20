import RustSearchPlain
import InstanceRecord

/- Bridge the existing numeric recording proof to the real production
   schedule. The instance is quoted separately from the packet, so
   check the graph and selector as well as the entire declaration state. -/
namespace F0029.RustSearch.Kernel
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (checkedHeader fn_items run_root RecordScope leaveBody)
open Instance.Run (subject start methods initDecl tables)

set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 1400000

theorem sameInput : subject = (capture.1.graph, capture.1.id.model) := by kernel_rfl

theorem installed : baseState true = Instance.Run.declared := by
  have h : declarations.run Instance.Run.initial = .ok ([],baseState true) := by
    refine Eq.trans ?_ (frame_spec (passed true))
    kernel_rfl
  have ok := tables.success
  simp only [Family.Decl.declarations,typePasses,bind_assoc] at ok
  rw [show declarations.run Instance.Run.initial = .ok ([],Instance.Run.declared) from ok] at h
  exact (Prod.mk.inj (Except.ok.inj h)).2.symm

theorem itinerary : atBodies true = (methods.map checkedHeader, Instance.Run.declared) := by
  have items := fn_items start.scope fun _ h =>
    (Methods.simple_item (List.all_eq_true.mp start.plain _ h)).1
  rw [start.list] at items
  have eq := scheduled_at true
  rw [installed,scheduled,ite_eq_left start.unitSize,run_root _ _ _ _ start.root.cur start.root.cur items] at eq
  exact (Option.some.inj eq).symm

theorem head_eq : firstHeader true = checkedHeader initDecl := by
  have h : methods = initDecl :: methods.tail := by kernel_rfl
  have eq : (atBodies true).1 = checkedHeader initDecl :: methods.tail.map checkedHeader := by
    rw [itinerary]
    dsimp only
    exact congrArg (List.map checkedHeader) h
  have cons : firstHeader true :: (atBodies true).1.tail = (atBodies true).1 :=
    List.cons_head_tail _
  exact (List.cons.inj (cons.trans eq)).1

/-- Turn a singleton recording visit into one production call. The
    original environment is restored with precisely the resulting log. -/
theorem visitOne {owner ns id hs s t h l u}
    (a : Tables ns id hs s t) (b : Start owner ns id hs t)
    (mem : h ∈ hs) (v : Visits ns id t [h] l u) :
    (invoke (checkedHeader h)).run (putLog t l) = .ok ((),putLog t u) := by
  cases v with
  | @cons _ _ _ mid _ hit tail =>
    have eq : mid = u := by cases tail; rfl
    subst mid
    have root : RecordScope owner id (putLog t l) :=
      ⟨⟨b.scope.plain.cur,b.scope.plain.root,b.scope.plain.subs,b.scope.plain.structs,
        b.scope.plain.types⟩,b.scope.other,b.scope.hit,b.scope.layout⟩
    refine run_root () (defineCallable h.1 none h.2) (putLog t l) (putLog t u)
      b.root.cur b.root.cur ?_
    rw [callable_body root (List.all_eq_true.mp b.valid _ mem)
      (List.all_eq_true.mp b.args _ mem) (a.installed _ mem).1,hit]
    change Except.ok ((),leaveBody (putLog t l) (putLog (enterBody ns id h t) u)) = _
    unfold leaveBody putLog enterBody
    dsimp only
    rw [← b.outside,← b.root.synthetic]

/-- Require a real transformer. An absent summary cannot justify the
    values observed by the next body and by lowering. -/
def initialNotes :=
  Instance.Run.initialPart.summary.get (by kernel_rfl)
    (notes (Family.Decl.capture Instance.Run.declared))

def returnSite : Site :=
  let .mk _ e _ := initDecl.2.body
  slot e.sp

theorem initialEmpty : Instance.Run.declared.tyAt = {} := by
  unfold Instance.Run.declared
  rw [Methods.frame,Instance.Run.types.frame]
  kernel_rfl

/-- Retain the exact checkpoint for a disjoint next segment. Its reads
    see all prior notes, and the initial reference graph has no edges. -/
structure Recorded (u : Log) : Prop where
  bound : subject = (capture.1.graph, capture.1.id.model)
  checked : Advance true (putLog Instance.Run.declared u)
  annotations : notes u = initialNotes
  fresh : ∀ x ∉ Instance.Run.initialPart.sites, u.types.get? x = none
  edges : ∀ x, u.refs.getD x [] = []

theorem recordedInit : ∃ u, Recorded u := by
  have mem : initDecl ∈ methods := by
    rw [show methods = initDecl :: methods.tail by kernel_rfl]
    exact .head _
  have empty : Instance.Run.declared.refs = {} := by
    unfold Instance.Run.declared
    rw [Methods.frame,Instance.Run.types.frame]
    rfl
  have free : ∀ x, (Family.Decl.capture Instance.Run.declared).types.get? x = none := by
    simp [Family.Decl.capture,initialEmpty]
  let part := Instance.Run.initialPart
  obtain ⟨u,v,track,unwritten,refs⟩ := part.run (Family.Decl.capture Instance.Run.declared)
    (of_decide_eq_true (by kernel_rfl)) (fun x _ => free x)
  refine ⟨u,sameInput,?_,?_,fun x hx => (unwritten x hx).trans (free x),?_⟩
  · unfold Advance
    rw [head_eq,itinerary]
    have hit := visitOne tables start mem v
    rw [put_capture] at hit
    exact hit
  · exact track _ (Option.some_get (show part.summary.isSome = true by kernel_rfl)).symm
  · intro x
    rw [refs]
    -- Segment.action stores an edge list conditional on the caller key.
    -- Check that even the matching branch is empty.
    have quiet : part.outgoing x = [] := by
      have pattern : part.outgoing = fun y =>
          if Pipeline.Surface.Tr.Fragment.headerKey initDecl = y then [] else [] := by kernel_rfl
      simp [pattern]
    simp [quiet,Family.Decl.capture,empty]

theorem both (record : Bool) : First record := by
  cases record with
  | false => exact firstPlain
  | true =>
    obtain ⟨u,h⟩ := recordedInit
    exact h.checked.first

theorem recordedTail {goal : St → Prop} (rest : ∀ u, Recorded u →
    ∃ t, Bodies (atBodies true).1.tail (putLog Instance.Run.declared u) t ∧ goal t) :
    ∃ t, Bodies (atBodies true).1 (atBodies true).2 t ∧ goal t := by
  obtain ⟨u,h⟩ := recordedInit
  obtain ⟨t,b,post⟩ := rest u h
  exact ⟨t,h.checked.resume b,post⟩

theorem Recorded.returnType {u} (h : Recorded u) :
    (notes u).ty returnSite = some (.def_ Instance.Run.idx) := by
  rw [h.annotations]
  kernel_rfl

/-- Reusing the plain no-write result would lose the recorded State type. -/
theorem rejectUnchanged : ¬ Advance true (atBodies true).2 := by
  obtain ⟨u,h⟩ := recordedInit
  have saved := h.returnType
  intro bad
  have run := h.checked
  unfold Advance at run bad
  have eq := (Prod.mk.inj (Except.ok.inj (run.symm.trans bad))).2
  rw [itinerary] at eq
  change putLog Instance.Run.declared u = Instance.Run.declared at eq
  have clear : u.types = {} := (congrArg St.tyAt eq).trans initialEmpty
  simp [notes,clear] at saved

#print axioms sameInput
#print axioms both
#print axioms recordedTail
#print axioms rejectUnchanged
run_cmd Induction.audit ``sameInput
run_cmd Induction.audit ``both
run_cmd Induction.audit ``recordedTail
run_cmd Induction.audit ``rejectUnchanged
end F0029.RustSearch.Kernel
