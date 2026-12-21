import B1SafetyDiagnosis
import ModelMeaning

namespace B1.V1.Safety
open Surface F0029 Receiver SetupProof Production

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}

-- Identify the request expansion by original input selection. This
-- includes repeated occurrences and does not assume a successful lookup.
private theorem expansion (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p) :
    k.source.invs = ts ∧ fr.deadlock.enabled = k.model.deadlock := by
  have input := Option.some.inj (k.source.frame.origin.symm.trans d.load.selection.selected)
  have requests := k.source.origins
  rw [input,planEq] at requests
  refine ⟨Option.some.inj (requests.symm.trans d.order.origins),?_⟩
  change fr.deadlock.enabled = k.source.frame.header.deadlock
  rw [input,d.enabled]
  rcases d.load.policy.2 with absent | ⟨_,enabled⟩
  · rw [absent]; rfl
  · rw [enabled]; rfl

theorem facts (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (same : Receiver.Matches row) :
    RowFacts (columns h.state) (PreLoad.ctx fr) (record fr.state.name.text row)
      k.model (value row) := by
  obtain ⟨invs,policy⟩ := expansion d planEq
  refine ⟨?_,policy,?_⟩
  · rw [Slots,k.observations,Machine.Source.observations,Machine.Source.checks,
      planEq,invs,List.map_map]
    exact (d.allRows row same).2 k.source.size (fun _ => none)
  · obtain ⟨_,_,_,_,resolved⟩ := d.inline.2
    rw [k.successors,Machine.Source.successors,planEq]
    exact resolved.next.run row same k.source.size

-- Only an actual generated check occupies the leading position.
theorem generatedZero {b : Bool} (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (same : Receiver.Matches row) (present : result row = some b) :
    q.reading.layout.delta = 1 ∧
    (k.model.invs[0]?).map (k.model.ev (Pipeline.Model.env (value row))) =
      some (.ok (.bool b)) := by
  have linked := (d.allRows row same).1
  have off := linked.offset
  rw [present] at off
  have src : (SourceSem.preds (PreLoad.ctx fr) (record fr.state.name.text row))[0]? =
      some (verdict b) := by
    unfold SourceSem.preds
    rw [show (PreLoad.ctx fr).frame = fr from rfl,linked.source,present]
    rfl
  have pos := (facts d planEq same).complete.atIndex 0
  simp only [List.getElem?_map] at pos
  exact ⟨off,by cases b; exact pos.2.1.mp src; exact pos.1.mp src⟩

-- The source occurrence, including its index, selects an actual
-- invariant. No default result for an absent index participates.
theorem namedIndex {i o f} (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (hit : fr.requests[i]? = some (o,f)) :
    k.source.index i = q.reading.layout.delta + i ∧ o.index = i ∧
    q.reading.layout.binding.reads (.predicateFalse (k.source.index i)) =
      some (.invariant (_root_.Scope.OccId.of o)) ∧
    (k.model.invs[k.source.index i]?).isSome := by
  obtain ⟨_,index,reads,r,_,ref,_,_,_,_,_⟩ := d.order.position hit
  have pos : k.source.index i = q.reading.layout.delta + i := by
    rw [Machine.Source.index,planEq,d.order.offset]
  have input := Option.some.inj (k.source.frame.origin.symm.trans d.load.selection.selected)
  refine ⟨pos,index,by rw [pos,reads],?_⟩
  rw [(k.request i (value σ)).1,input,ref]
  rfl

theorem localAgreement (d : Plan g c h q u fr σ p ts) (planEq : k.source.plan = p)
    (same : Receiver.Matches row) :
    SourceSem.diagnose (PreLoad.ctx fr) (record fr.state.name.text row) = .ok none ↔
      k.model.Local (value row) :=
  (facts d planEq same).iff_local

#print axioms facts
#print axioms generatedZero
#print axioms namedIndex
#print axioms localAgreement
end B1.V1.Safety
