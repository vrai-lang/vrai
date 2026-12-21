import ProductionOrder

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

-- Selection, setup, resolution and every observation use one source load.
structure Plan (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (u : Frame.Input) (fr : SourceSem.Frame) (σ : State (columns h.state))
    (p : Machine.Program) (ts : List Machine.Term) : Prop where
  load : LoadProof.Loaded g c h q u fr σ
  prep : Prepared h (PreLoad.ctx fr) u
  inline : Methods.Inline g c h q (PreLoad.ctx fr) u p
  read : Machine.resolveInput g c.model u = .ok p
  enabled : u.deadlock = true
  order : Order h q u fr p ts
  allRows : ∀ row : State (columns h.state), Receiver.Matches row →
    Linked fr q.reading.layout h.state row ∧
    ∀ depth δ, (SourceSem.preds (PreLoad.ctx fr) (record fr.state.name.text row)).map observe =
      (p.generated.toList ++ ts).map fun t => some (t.evalIn depth δ (ambient row))

theorem plan (s : Formed g c h q) (room : Within q.cost) :
    ∃ u fr σ p ts, Plan g c h q u fr σ p ts := by
  obtain ⟨u,fr,σ,d⟩ := LoadProof.close s room
  have prep := SetupProof.prepare s room d.ready d.selection.state d.aligned
  obtain ⟨p,ok⟩ := Methods.resolve s room d.ready (crossed d)
  obtain ⟨_,_,_,_,done⟩ := ok.2
  obtain ⟨ts,order⟩ := ordered s d prep done
  obtain ⟨_,enabled,input⟩ := inputs s d
  exact ⟨u,fr,σ,p,ts,d,prep,ok,input.trans ok.1,enabled,order,
    fun row same => ⟨SetupProof.link s prep d.matchesFrame same,
      observations s d prep done order row same⟩⟩

#print axioms plan
end B1.V1.Production
