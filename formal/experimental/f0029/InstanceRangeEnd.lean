import InstanceRangeLimit
import InstanceDirectEnd

namespace F0029.Instance.Case
open _root_.Surface Family.Decl
open Pipeline.Surface.Tr.Fragment (headers headerKey bodyLoop)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000
set_option Elab.async false

def methods := items.flatMap headers

theorem ready : Direct.MethodsReady (Calls.schema witness) nominal ownerId methods atEntry := by
  refine ⟨⟨?_,of_decide_eq_true (by kernel_rfl),?_,columns,by kernel_rfl⟩,by kernel_rfl,
    by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,?_,by kernel_rfl,by kernel_rfl⟩
  · exact ⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl⟩
  · rw [show atEntry.names = populated.names by kernel_rfl]
    exact visible.names _ _ (by kernel_rfl)
  · have exactTable :
        methods.map (fun f => (Calls.locate methods (headerKey f)).bind
          (Calls.read (Calls.schema witness) nominal ownerId)) =
        methods.map (fun f => some (Methods.callable nominal ownerId f.2)) := by kernel_rfl
    intro f mem
    rw [show atEntry.callables = declared.callables by kernel_rfl]
    exact (callables.exact _).1.trans (List.map_inj_left.mp exactTable f mem)

theorem requests : Direct.Requests ownerId witness.header atEntry := by
  have hits := requested.2.2.1
  refine ⟨⟨by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,by kernel_rfl,
    by kernel_rfl,by kernel_rfl⟩,?_,by kernel_rfl,?_,?_,?_,?_⟩
  · rw [show atEntry.model = (start subject.1 file model units).model by kernel_rfl,
      selection.exactEntries,entries,show suffix witness.filters = [] by kernel_rfl,
      List.append_nil]
  · have count : witness.header.invs.isEmpty = false := by kernel_rfl
    intro missing
    simp [Frame.Input.invs,missing] at count
  · exact (hits _ (.head _)).1
  · exact (hits _ (.tail _ (.head _))).1
  · intro p hp
    apply (hits (key p,.fn [.def_ ownerId] .bool) _).1
    unfold Calls.targets
    exact List.mem_append_right _ (List.mem_map.mpr ⟨p,List.mem_append_left _ hp,rfl⟩)

theorem loop :
    Check.defineCallables.run atEntry = (bodyLoop methods []).run atEntry ∧
    methods.map headerKey = (witness.header.init :: witness.header.next ::
      witness.header.invs).map key := ⟨ready.start,by kernel_rfl⟩

theorem settings (l : Log) :
    (Check.lowerModel false).run (putLog atEntry l) =
      .ok (Direct.info witness.header,Direct.result ownerId witness.header (putLog atEntry l)) :=
  Direct.lower (requests.logged l)

theorem afterBodies {l : Log}
    (runs : Visits nominal ownerId atEntry methods (capture atEntry) l)
    (none : ∀ x, l.refs.getD x [] = []) :
    Check.checkModelInfo subject.1 subject.2 true false =
      .ok (Direct.info witness.header,
        {Direct.result ownerId witness.header (putLog atEntry l) with effects := []}) :=
  entry.2.1.trans (Direct.finish requests ready runs (Direct.noEdges none))

/-- Resolve the initializer in both slots to trigger the receiver check. -/
theorem rejectWrongNext (l : Log) :
    let p := witness.header.init
    let xs := ("init",p.expr) :: ("next",p.expr) :: properties witness.header.tail
    (Check.behavior xs "model" atEntry.model.name).run (putLog atEntry l) =
      .error {
        span := p.expr.sp
        msg := s!"{key p} must take only `self` and return the state init returns"} := by
  let q := requests.logged l
  have a := method_ref q.root witness.header.init "init" q.init
  have b := method_ref (q.root.recordRef witness.header.init) witness.header.init "next" q.init
  simp only [Check.behavior,List.lookup,beq_self_eq_true,
    show ("next" == "init") = false by decide,StateT.run_bind,a,Direct.pass]
  simp [b,Direct.pass]
  rfl

/-- Executable check of the fields needed by the body proof. Counts are
observations from production, not premises for afterBodies. -/
private def observe : Option (Nat × Nat × Nat × Nat) := do
  let .ok ([],t) := Check.defineCallables.run atEntry | none
  let .ok (actual,u) := Calls.atBodies atEntry | none
  let expected := Direct.info witness.header
  guard (actual.invariants == expected.invariants && actual.deadlock == expected.deadlock)
  guard (t.wantAt.isEmpty && t.refs.isEmpty && t.pending.isEmpty && t.resClash.isEmpty)
  guard (t.tyAt.size > atEntry.tyAt.size && u.resAt.size == t.resAt.size + methods.length)
  return (t.tyAt.size - atEntry.tyAt.size,t.patTy.size,t.resAt.size,u.resAt.size)

#guard observe.isSome
#eval observe
#print axioms rejectWrongNext
run_cmd Induction.audit ``rejectWrongNext
#print axioms loop
#print axioms settings
#print axioms afterBodies
run_cmd Induction.audit ``loop
run_cmd Induction.audit ``settings
run_cmd Induction.audit ``afterBodies
end F0029.Instance.Case
