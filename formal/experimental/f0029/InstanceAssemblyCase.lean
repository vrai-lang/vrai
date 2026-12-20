import InstanceAssembly
import InstanceFinite

namespace F0029.Instance.Run
open _root_.Surface Family.Decl Pipeline.Surface
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000
set_option Elab.async false

private theorem clear {info st}
    (ok : Family.finish initial = .ok (info,st)) : st.effects = [] := by
  simp only [Family.finish,bind,Except.bind,pure,Except.pure] at ok
  split at ok
  · contradiction
  · cases Except.ok.inj ok; rfl

-- The translator labels each slot with the declaration's unqualified
-- name. Check it against this occurrence, not just the qualified lookup.
private theorem memberName {p m} (mem : p ∈ frame.invs) (found : source methods p = some m) :
    m.2.name.text = p.member.text := by
  have all : frame.invs.all (fun p =>
      (source methods p).any (fun r => r.2.name.text == p.member.text)) = true := by kernel_rfl
  have row := List.all_eq_true.mp all p mem
  simpa [found] using row

/-- These equations hold even for a translator error. No successful
translation or verdict is needed as a premise. -/
theorem assembly : Finite.Certified checked Finite.Run.claim ∧ ∃ st a b,
    Check.checkModelInfo subject.1 subject.2 true false =
      .ok ({invariants := frame.invs.map key,deadlock := frame.deadlock},st) ∧
    Front.run subject.1 subject.2 = .ok st ∧
    Tr.behaviorOf st = .ok ⟨0,frame.init.owner.text,(a,0,key frame.init),(b,0,key frame.next)⟩ ∧
    (Family.requests st).mapM (Tr.refName st) = .ok (Assembly.names frame) ∧
    Tr.trModel st = (Assembly.bodies st frame a b).map (·.model frame) ∧
    Tr.trFull st = (Assembly.bodies st frame a b).map (Assembly.finish frame) ∧
    Tr.accept subject.1 subject.2 = Tr.trFull st := by
  obtain ⟨⟨_,st,ok,read,links⟩,cert⟩ := finite
  have empty := clear (checker.symm.trans ok)
  have front : Front.run subject.1 subject.2 = .ok st := by
    rw [Front.run,Check.checkModel,ok]; rfl
  have absent := Assembly.defaults (d := ⟨header.carrier,header.labels,header.atomSpan⟩) read
    (by kernel_rfl) (by kernel_rfl) (by kernel_rfl)
  have keys := Assembly.readNames read (by
    intro p mem
    obtain ⟨m,hit,ref⟩ := (links p (.tail _ (.tail _ mem))).1.2
    simp only [Tr.refName,ref,bind,Except.bind,pure,Except.pure,memberName mem hit])
  obtain ⟨a,b,act⟩ := Assembly.actions read (links frame.init (.head _)).1.1
    (links frame.next (.tail _ (.head _))).1.1 empty
  exact ⟨cert,st,a,b,ok,front,act,keys,Assembly.model read absent act,
    Assembly.full read absent act keys,Assembly.accept_eq (file := file) (by kernel_rfl) front empty⟩

-- Drop an occurrence even if a second, identical reference remains.
theorem rejectDrop : ∃ st, Front.run subject.1 subject.2 = .ok st ∧
    (Family.requests st).mapM (Tr.refName st) ≠ .ok (Assembly.names frame).tail := by
  obtain ⟨_,st,_,_,_,front,_,names,_⟩ := assembly
  refine ⟨st,front,?_⟩
  rw [names]
  intro eq
  have lengths := congrArg List.length (Except.ok.inj eq)
  exact (of_decide_eq_true (show decide ((Assembly.names frame).length ≠
    (Assembly.names frame).tail.length) = true by kernel_rfl)) lengths

#print axioms rejectDrop
run_cmd Induction.audit ``rejectDrop
#print axioms assembly
run_cmd Induction.audit ``assembly

-- Separate executable comparison. No evaluation result is a proof input.
def productionAgrees : Bool := Id.run do
  let .ok _ := Check.checkModel subject.1 subject.2 false | return false
  let .ok t := Tr.accept subject.1 subject.2 | return false
  let generated := checked.source.plan.generated.toList.map fun _ => typesName
  return !t.assumptionsOnly && t.state == frame.init.owner.text &&
    t.invNames == generated ++ Assembly.names frame &&
    t.model.M.invs.length == t.invNames.length && t.model.M.deadlock == frame.deadlock &&
    t.ignored.isEmpty && t.propErrs.isEmpty

#guard productionAgrees

end F0029.Instance.Run
