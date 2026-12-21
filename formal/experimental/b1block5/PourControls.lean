import PourAssignments

namespace B1.V1.Receiver.Pour
open Surface F0029 Strict Tests

set_option maxRecDepth 32768
set_option maxHeartbeats 15000000
set_option pp.maxSteps 80

-- Specialize only after the uniform proof. These observations check
-- non-vacuity and distinguish a changed local from the old field.
def pair (x y : Int) : State d.cs :=
  fun i => if i.val = 0 then (.int x,.int x) else (.int y,.int y)

def Observes (u : Use) (x : Ident) (rhs : Expr) (σ : State d.cs)
    (src : SourceSem.Res SourceSem.Val) (tgt : TypedTLA.EvalRes) : Prop :=
  compute d.ctx (initial d.ctx σ) u x rhs = src ∧
  ∃ last, Pass.first d.l (globals d.h.items) = .ok (last,[]) ∧
    ∀ methods, let l := actionLayout last methods
      ∃ init right, Machine.actionValue l true [] u.expr = some init ∧
        Machine.expression (inner l u x) true [x.text] (some .int) rhs = some right ∧
        ∀ xs depth δ, (Machine.Term.bind x.text init right).evalIn depth δ
          (stage (ambient σ) xs) = tgt

private theorem specialize {u x y rhs a b}
    (proof : AssignedAt graph call d.h q d.cs d.ctx d.l next fn u x y rhs)
    (key : ∃ i : Fin d.cs.length, y.text = (d.cs.get i).key ∧ (d.cs.get i).slot = .int)
    (src : SourceSem.Res SourceSem.Val) (tgt : TypedTLA.EvalRes)
    (read : compute d.ctx (initial d.ctx (pair a b)) u x rhs = src)
    (unique : ∀ z, Related .int src z → z = tgt) :
    Observes u x rhs (pair a b) src tgt := by
  have ok : Matches (pair a b) := Fin.cases (.int a) (Fin.cases (.int b) (fun i => Fin.elim0 i))
  obtain ⟨_,_,last,_,done,all⟩ := proof
  refine ⟨read,last,done.firstPass,?_⟩
  intro methods
  obtain ⟨_,init,_,right,app,_,r⟩ := all methods
  refine ⟨init,right,app.read,?_,?_⟩
  · obtain ⟨i,name,slot⟩ := key
    have rel := (r.tail.result _ ok [] 0).1
    have eq := (rel.lookup i).2.1
    rw [← name,slot] at eq
    have hit := r.tail.read
    dsimp only at hit
    rw [eq] at hit
    exact hit
  · intro xs depth δ
    have ev := r.run _ ok xs depth δ
    rw [read] at ev
    exact unique _ ev

-- If the new value 4 replaced self.big, this would return 3.
theorem changedBig : Observes first big remSmall.2 (pair 1 3) (.ok (.int 0)) (.ok (.int 0)) := by
  apply specialize assignSmall ⟨⟨1,by decide +kernel⟩,rfl,rfl⟩ _ _ (by rfl')
  intro z ok
  cases ok with | ok same => cases same; rfl

-- If the new value 3 replaced self.small, this would return 5.
theorem changedSmall : Observes second small remBig.2 (pair 5 1) (.ok (.int 3)) (.ok (.int 3)) := by
  apply specialize assignBig ⟨⟨0,by decide +kernel⟩,rfl,rfl⟩ _ _ (by rfl')
  intro z ok
  cases ok with | ok same => cases same; rfl

-- Out of the reachable rectangle, still in the scalar carrier.
theorem reachedOverflow :
    Observes first big remSmall.2 (pair 9223372036854775807 1) .fault .err := by
  apply specialize assignSmall ⟨⟨1,by decide +kernel⟩,rfl,rfl⟩ _ _ (by rfl')
  intro z ok
  cases ok; rfl

end B1.V1.Receiver.Pour
