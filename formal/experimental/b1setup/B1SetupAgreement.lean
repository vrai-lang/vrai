import B1SetupSource

namespace B1.V1.SetupProof
open Surface F0029 Receiver

variable {g : Graph} {c : Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {u : Frame.Input} {σ : State (columns h.state)}

-- None means no slot. A present false is a failing comparison.
def result {st : StructItem} (row : State (columns st)) : Option Bool :=
  if (intervals st).isEmpty then none else some ((intervals st).all (holds row))

theorem readings (p : Prepared h ctx u) (same : Receiver.Matches σ) :
    let r := result σ
    ctx.frame.bounded = .ok r.isSome ∧
    SourceSem.generated ctx.frame (Receiver.record ctx.frame.state.name.text σ) =
      .ok (r.map verdict) ∧
    ∀ depth δ, (Machine.stateBounds (base h.state) h.state.fields).map
      (fun ts => ts.map fun t => t.evalIn depth δ (ambient σ)) =
      some (r.map fun b => .ok (.bool b)) := by
  obtain ⟨bounded,generated⟩ := source p same
  dsimp only [result]
  refine ⟨?_,?_,fun depth δ => ?_⟩
  · rw [bounded]; cases (intervals h.state).isEmpty <;> rfl
  · rw [generated]; cases (intervals h.state).isEmpty <;> rfl
  · rw [evaluate p same]; cases (intervals h.state).isEmpty <;> rfl

private theorem indexed {fr : SourceSem.Frame} {l : Layout}
    (frame : B1.Matches fr l) (ord : ordered l = true) :
    fr.requests.map (fun r => Scope.Slot.request r.1.index) =
      (List.range l.sites.length).map Scope.Slot.request ∧
    ∀ {i o f}, fr.requests[i]? = some (o,f) →
      o.index = i ∧ l.binding.reads (.predicateFalse (l.delta + i)) =
        some (.invariant (Scope.OccId.of o)) := by
  have parts := ord
  simp only [ordered,Bool.and_eq_true,decide_eq_true_eq] at parts
  have ids := frame.2.2.1.trans parts.1.1.1
  have exactAt : ∀ {i o f}, fr.requests[i]? = some (o,f) →
      o.index = i ∧ l.binding.reads (.predicateFalse (l.delta + i)) =
        some (.invariant (Scope.OccId.of o)) := by
    intro i o f hit
    have someId := congrArg (fun xs => xs[i]?) ids
    simp only [List.getElem?_map,hit,Option.map_some] at someId
    obtain ⟨r,atI,rEq⟩ := Option.map_eq_some_iff.mp someId.symm
    obtain ⟨idx,_,pos,_,_,read⟩ := ordered_at ord atI
    rw [rEq] at idx read
    rw [pos] at read
    exact ⟨idx,read⟩
  refine ⟨?_,exactAt⟩
  have len := congrArg List.length ids
  simp only [List.length_map] at len
  apply List.ext_getElem (by simp [len])
  intro i ha hb
  have existsAt : i < fr.requests.length := by simpa using ha
  obtain ⟨o,f,atI⟩ : ∃ o f, fr.requests[i]? = some (o,f) :=
    ⟨_,_,List.getElem?_eq_getElem existsAt⟩
  have eq := (List.getElem?_eq_some_iff.mp atI).choose_spec
  simp [eq,(exactAt atI).1]

structure Linked (fr : SourceSem.Frame) (l : Layout) (st : StructItem)
    (row : State (columns st)) : Prop where
  inventory : Inventory st l
  bounded : fr.bounded = .ok (result row).isSome
  slots : fr.slots = .ok l.binding.slots
  offset : l.delta = (result row).toList.length
  named : ∀ {i o f}, fr.requests[i]? = some (o,f) →
    o.index = i ∧ l.binding.reads (.predicateFalse (l.delta + i)) =
      some (.invariant (Scope.OccId.of o))
  source : SourceSem.generated fr (Receiver.record fr.state.name.text row) =
    .ok ((result row).map verdict)
  machine : ∀ depth δ, (Machine.stateBounds (base st) st.fields).map
    (fun ts => ts.map fun t => t.evalIn depth δ (ambient row)) =
    some ((result row).map fun b => .ok (.bool b))

-- Alignment uses original occurrence and declaration identity. In particular
-- there is no Outcome.agrees, frame.slots or evaluation success assumption.
theorem link (s : Formed g c h q) (p : Prepared h ctx u)
    (frame : B1.Matches ctx.frame q.reading.layout) (same : Receiver.Matches σ) :
    Linked ctx.frame q.reading.layout h.state σ := by
  have inv := inventory s p frame
  obtain ⟨requests,named⟩ := indexed frame s.positions
  obtain ⟨bounded,src,machine⟩ := readings p same
  refine ⟨inv,bounded,?_,?_,named,src,machine⟩
  · unfold SourceSem.Frame.slots
    rw [bounded,requests,inv.slots]
    rcases inv.offset with ⟨nil,none,_⟩ | ⟨ne,⟨t,someTerm⟩,_⟩
    · rw [result,nil,none]; rfl
    · simp only [result,someTerm,List.isEmpty_eq_false_iff.mpr ne]; rfl
  · rw [Layout.delta,inv.sites,result]
    cases intervals h.state <;> rfl

#print axioms source
#print axioms readings
#print axioms link
end B1.V1.SetupProof
