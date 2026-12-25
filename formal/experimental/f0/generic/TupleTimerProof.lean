import TupleTimer

namespace TupleProof.Timer
open SourceSem F0.Canonical

def Inv (l : Layout) (h t a : Int) :=
  1 ≤ h ∧ h ≤ l.last ∧ 0 ≤ t ∧ t ≤ l.horizon ∧ 0 ≤ a ∧ a ≤ l.cap

def Holds (l : Layout) (v : Val) := ∃ h t a, v = l.row h t a ∧ Inv l h t a

variable {l : Layout} {c : Context} {h t a j : Int}

theorem times : j ∈ l.times ↔ 0 ≤ j ∧ j ≤ l.horizon := by
  simp [Layout.times]
  constructor
  · rintro ⟨i,hi,rfl⟩
    omega
  · intro hj
    exact ⟨j.toNat, by omega, by omega⟩

theorem small {x : Int} (lo : 0 ≤ x) (hi : x ≤ maxI64) : checked x = .ok (.int x) := by
  have low : minI64 ≤ x := by unfold minI64; omega
  simp [SourceSem.checked,inRange,low,hi]

theorem reset_ok (b : Bridge l c) (inv : Inv l h t a) :
    Batch.Good (Holds l) (reset l c.ctx h t a) := by
  obtain ⟨hl,hu,hc,_⟩ := b.limits
  unfold Inv at inv
  obtain ⟨k,hk,he⟩ : ∃ k, (1 ≤ k ∧ k ≤ l.last) ∧ inc l h = .ok (.int k) := by
    by_cases e : h = l.last
    · exact ⟨1,⟨by decide,hl⟩,by simp [inc,boolOf,Bind.bind,Res.bind,e,pure]⟩
    · refine ⟨h+1,⟨by omega,by omega⟩,?_⟩
      simp [inc,boolOf,Bind.bind,Res.bind,e,pure,add,small (x:=h+1) (by omega) (by omega)]
  unfold reset
  rw [he]
  by_cases en : a ≥ l.threshold
  · rw [decide_eq_true en]
    change Batch.Good _ (Run.ofRes (do
      let vs ← assemble c.ctx c.ctx.frame.state.fields [(l.dial,.int k),(l.age,.int 0)]
        (some (l.row h t a)) l.span
      pure (.record l.owner [l.dial,l.clock,l.age] (.ofList vs))))
    rw [b.write]
    refine ⟨[l.row k t 0],rfl,?_⟩
    simp only [List.forall_mem_singleton]
    exact ⟨k,t,0,rfl,by unfold Inv; omega⟩
  · rw [decide_eq_false en]
    exact ⟨[],rfl,by simp⟩

theorem advance_eq (b : Bridge l c) (inv : Inv l h t a) (hj : j ∈ l.times) (e : j ≥ t) :
    advance l c.ctx h t a j =
      if a+(j-t) ≤ l.cap then .done [l.row h j (a+(j-t))] false else .done [] false := by
  have := times.mp hj
  have := b.limits
  unfold Inv at inv
  have d : delta t a j = .ok (.int (a+(j-t))) := by
    unfold delta sub
    rw [small (x:=j-t) (by omega) (by omega)]
    exact small (x:=a+(j-t)) (by omega) (by omega)
  unfold advance
  rw [decide_eq_true e,d]
  by_cases k : a+(j-t) ≤ l.cap
  · rw [ite_eq_left k]; simp only [gate,Bind.bind,Res.bind,pure,boolOf,intOf,k,decide_true]; rfl
  · simp [gate,Bind.bind,Res.bind,pure,boolOf,intOf,k]

theorem batch_ok (b : Bridge l c) (inv : Inv l h t a) :
    Batch.Good (Holds l) (batch l c.ctx h t a) := by
  apply Batch.concat
  simp only [List.forall_mem_singleton]
  apply Batch.concat
  rw [List.forall_mem_cons,List.forall_mem_singleton]
  refine ⟨reset_ok b inv,Batch.concat ?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  by_cases e : j ≥ t
  · rw [advance_eq b inv hj e]
    split
    · refine ⟨_,rfl,?_⟩
      simp only [List.forall_mem_singleton]
      have := times.mp hj
      exact ⟨_,_,_,rfl,by unfold Inv at *; omega⟩
    · exact ⟨[],rfl,by simp⟩
  · unfold advance
    rw [decide_eq_false e]
    exact ⟨[],rfl,by simp⟩

theorem live (b : Bridge l c) (inv : Inv l h t a) : batch l c.ctx h t a ≠ .done [] false := by
  intro e
  have m : t ∈ l.times := times.mpr ⟨inv.2.2.1,inv.2.2.2.1⟩
  have outer := Batch.empty e _ (List.mem_cons_self ..)
  have arms := Batch.empty outer _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have stay := Batch.empty arms _ (List.mem_map_of_mem (f:=advance l c.ctx h t a) m)
  rw [advance_eq b inv m (by omega)] at stay
  simp [inv.2.2.2.2.2] at stay

theorem establish {g m scope} (bound : Bound g m scope c) (b : Bridge l c) :
    F0.Canonical.Safe g m scope := by
  apply inductionSafe bound (Holds l)
  · intro v hv
    rw [b.start] at hv
    obtain ⟨i,hi,vs⟩ := List.mem_flatMap.mp hv
    obtain ⟨t,ht,rfl⟩ := List.mem_map.mp vs
    have := List.mem_range.mp hi
    have := times.mp ht
    have := b.limits
    exact ⟨_,_,_,rfl,by unfold Inv; rw [Int.ofNat_eq_natCast]; omega⟩
  · rintro _ ⟨h,t,a,rfl,inv⟩ w edge
    obtain ⟨ws,run,hws⟩ := batch_ok b inv
    rw [Context.edges,Context.transition,b.actions,run] at edge
    exact hws w (Batch.raw edge)
  · rintro _ ⟨h,t,a,rfl,inv⟩
    obtain ⟨ws,run,_⟩ := batch_ok b inv
    have ne : ws ≠ [] := fun e => live b inv (by rw [run,e])
    apply completed
    rw [diagnose,b.actions,run,b.marks]
    obtain ⟨p,q,r,s,_⟩ := inv
    simp [bounds,p,q,r,s,isGap,firstIndex,ne]

end TupleProof.Timer

macro "timer_bridge" : tactic => `(tactic| (
  constructor
  · rfl
  · intros; rfl
  · intros; rfl
  · intros; rfl
  · decide +kernel))
