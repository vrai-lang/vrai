import B1ViolationScan

namespace B1.V1.Violation
open Surface F0029 Receiver SetupProof Production Safety

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}

-- Physical position, original request (including spans), binding and
-- resolved method all belong to the same occurrence.
def Site (h : Header) (q : Candidate) (u : Frame.Input) (fr : SourceSem.Frame)
    {name : String} (k : Machine.Checked g name) (i j : Nat) (owner member : String) : Prop :=
  k.source.index i = j ∧ q.reading.layout.delta + i = j ∧
  ∃ o f r, fr.requests[i]? = some (o,f) ∧ h.inv.invariants[i]? = some o ∧
    o.index = i ∧ o.key = [owner,member] ∧
    q.reading.layout.binding.reads (.predicateFalse j) =
      some (.invariant (_root_.Scope.OccId.of o)) ∧
    u.invs[i]? = some r ∧ k.source.frame.header.invs[i]? = some r ∧
    r.key = (owner,member) ∧ LoadProof.Resolved h o r f ∧ (k.model.invs[j]?).isSome

variable {i j m : Nat} {a b : String}

private theorem decode (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (e : tag k m = some (.invariant i j a b)) : m = j ∧ Site h q u fr k i j a b := by
  unfold tag at e
  split at e
  · cases e
  rename_i lower
  simp only [Option.map_eq_some_iff,Finite.Failure.invariant.injEq] at e
  obtain ⟨r,atR,idx,rfl,rfl,rfl⟩ := e
  have physical : k.source.index i = m := by
    unfold Machine.Source.index at lower idx ⊢
    omega
  have input := Option.some.inj (k.source.frame.origin.symm.trans d.load.selection.selected)
  have len := congrArg List.length d.load.paths
  simp only [List.length_map] at len
  rw [idx] at atR
  have inside : i < fr.requests.length := by
    rw [len,← input]
    exact List.getElem?_eq_some_iff.mp atR |>.choose
  have hit := List.getElem?_eq_getElem inside
  generalize fr.requests[i] = z at hit
  obtain ⟨o,f⟩ := z
  obtain ⟨occ,_,_,r',_,read,res,_⟩ := d.order.position hit
  obtain ⟨off,num,bound,present⟩ := namedIndex d planEq hit
  have er : r = r' := Option.some.inj (atR.symm.trans (by rw [input,read]))
  subst r'
  rw [physical] at off bound present
  refine ⟨rfl,physical,off.symm,o,f,r,hit,occ,num,?_,bound,read,atR,rfl,res,present⟩
  rw [Scope.RequestOcc.key,res.written]
  rfl

theorem named (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (same : Receiver.Matches row) :
    Finite.diagnose k (value row) = some (.invariant i j a b) ↔
      SourceSem.diagnose (PreLoad.ctx fr) (record fr.state.name.text row) =
        .ok (some (.predicateFalse j)) ∧ Site h q u fr k i j a b := by
  have r := facts d planEq same
  constructor
  · intro e
    obtain ⟨why,answer⟩ := r.total
    rw [compare r answer] at e
    cases why with
    | none => contradiction
    | some why =>
      cases why <;> simp only [convert,Option.some.injEq,reduceCtorEq] at e
      obtain ⟨rfl,site⟩ := decode d planEq e
      exact ⟨answer,site⟩
  · rintro ⟨answer,idx,_,_,_,ref,_,_,_,_,_,_,atR,key,_⟩
    rw [compare r answer,convert,tag,← idx]
    simp only [Machine.Source.index,Nat.add_zero,Nat.add_sub_cancel_left,
      Nat.not_lt.mpr (Nat.le_add_right _ i),ite_false,atR,Option.map_some]
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj key
    rfl

-- No lookup failure is possible for a diagnosed false slot. In particular
-- an unrequested bound failure cannot select the first named occurrence.
theorem total (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (same : Receiver.Matches row)
    (bad : SourceSem.diagnose (PreLoad.ctx fr) (record fr.state.name.text row) =
      .ok (some (.predicateFalse j))) :
    (j = 0 ∧ q.reading.layout.delta = 1 ∧ Finite.diagnose k (value row) = some .generated) ∨
    ∃ i a b, Site h q u fr k i j a b ∧ Finite.diagnose k (value row) = some (.invariant i j a b) := by
  have r := facts d planEq same
  have answer := compare r bad
  rw [convert] at answer
  by_cases lt : j < k.source.index 0
  · left
    rw [tag,ite_eq_left lt] at answer
    rw [Machine.Source.index,planEq,Nat.add_zero] at lt
    rw [← d.order.offset]
    cases eq : p.generated <;> simp [eq] at lt ⊢
    exact ⟨lt,answer⟩
  right
  let i := j - k.source.index 0
  have idx : k.source.index i = j := Nat.add_sub_of_le (Nat.le_of_not_lt lt)
  have hit : (k.model.invs[j]?).isSome := by
    cases SourceSem.diagnose_explains bad with
    | predicateFalse _ _ _ _ _ atSlot _ =>
      have pos := (r.complete.atIndex j).2.1.mp atSlot
      rw [List.getElem?_map] at pos
      exact (Option.isSome_map.symm.trans (congrArg Option.isSome pos))
  rw [← idx,(k.request i (value row)).1] at hit
  obtain ⟨ref,read⟩ := Option.isSome_iff_exists.mp hit
  have e : tag k j = some (.invariant i j ref.owner.text ref.member.text) := by
    rw [tag,ite_eq_right lt]
    exact congrArg (Option.map fun r : Frame.Ref => Finite.Failure.invariant i j r.owner.text
      r.member.text) read
  exact ⟨_,_,_,(decode d planEq e).2,answer.trans e⟩

#print axioms named
#print axioms total
end B1.V1.Violation
