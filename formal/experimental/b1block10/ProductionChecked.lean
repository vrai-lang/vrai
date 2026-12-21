import ProductionEvidence

namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

theorem Plan.crossed (d : Plan g c h q u fr σ p ts) (s : Formed g c h q)
    (room : Within q.cost) :
    cross g c q.reading.layout = true ∧ Agreement g c.model q.reading.layout := by
  have slots := (d.allRows _ d.load.same).1.slots
  have identity := d.load.matchesFrame.2.2.2.2.1
  have enabled : fr.deadlock.enabled = q.reading.layout.binding.deadlock.enabled := by
    rw [← identity]
    cases fr.deadlock <;> rfl
  apply crossing ⟨⟨h,s⟩,room⟩
  simp only [agrees,SourceSem.Outcome.agrees,d.load.ready,s.positions,
    Bool.true_and,Bool.and_eq_true,decide_eq_true_eq]
  exact ⟨⟨slots,enabled⟩,d.load.matchesFrame⟩

-- All links hold for the checked program returned by the real producer.
-- The ordered lists describe the entire expansion, before deduplication.
structure Equations (h : Header) (q : Candidate) (fr : SourceSem.Frame) (p : Machine.Program)
    (k : Machine.Checked g c.model) : Prop where
  plan : k.source.plan = p
  init : k.source.plan.init = p.init
  next : k.source.plan.next = p.next
  entry : k.source.entry = p.init
  constants : k.source.plan.constants = []
  assumptions : k.source.assumes = []
  load : k.load = .ready
  enabled : k.model.deadlock = true
  offset : ∀ i, k.source.index i = q.reading.layout.delta + i
  first : k.model.evA (fun _ => none) k.model.init =
    p.init.run k.source.size (fun _ => none)
  start : Actions.Agrees (columns h.state) (PreLoad.ctx fr)
    (SourceSem.runBody (PreLoad.ctx fr) none fr.init) (k.model.evA (fun _ => none) k.model.init)
  step : ∀ row : State (columns h.state), Receiver.Matches row →
    Actions.Agrees (columns h.state) (PreLoad.ctx fr)
      (SourceSem.step (PreLoad.ctx fr) (record fr.state.name.text row))
      (k.model.evA (Pipeline.Model.env (value row)) k.model.next)
  observations : ∀ row : State (columns h.state), Receiver.Matches row →
    (SourceSem.preds (PreLoad.ctx fr) (record fr.state.name.text row)).map observe =
      (k.model.invs.map (k.model.ev (Pipeline.Model.env (value row)))).map some

theorem Plan.equations (d : Plan g c h q u fr σ p ts) (k : Machine.Checked g c.model)
    (same : k.source = d.source) : Equations (c := c) h q fr p k := by
  obtain ⟨_,_,_,_,r⟩ := d.inline.2
  have plan : k.source.plan = p := congrArg Machine.Source.plan same
  have constants := (congrArg Machine.Program.constants plan).trans d.empty.2.1
  have assumes : k.source.assumes = [] := congrArg Machine.Source.assumes same
  have entry : k.source.entry = p.init := by rw [Machine.Source.entry,constants,List.foldr_nil,plan]
  have first : k.model.evA (fun _ => none) k.model.init =
      p.init.run k.source.size (fun _ => none) := by rw [k.initial,Machine.Source.initial,entry]
  refine ⟨plan,congrArg _ plan,congrArg _ plan,entry,constants,assumes,?_,?_,?_,first,?_,?_,?_⟩
  · rw [k.load_eq,Machine.Source.load,Machine.Source.constants,Machine.Source.assumptions,
      constants,assumes]
    rfl
  · change k.source.frame.header.deadlock = true
    rw [same]; exact d.enabled
  · intro i
    rw [Machine.Source.index,plan,d.order.offset]
  · rw [first]; exact r.init.run _
  · intro row matched
    rw [k.successors,Machine.Source.successors,plan]
    exact r.next.run row matched _
  · intro row matched
    rw [k.observations,same,Machine.Source.observations,List.map_map]
    exact (d.allRows row matched).2 _ (fun _ => none)

def Produced (g : Graph) (c : _root_.Scope.Invocation) (h : Header) (q : Candidate)
    (k : Machine.Checked g c.model) :=
  cross g c q.reading.layout = true ∧ Agreement g c.model q.reading.layout ∧
  ∃ u fr σ p ts, ∃ d : Plan g c h q u fr σ p ts,
    k.source = d.source ∧ Equations (c := c) h q fr p k

theorem produce (s : Formed g c h q) (room : Within q.cost) :
    ∃ k, Machine.produce g c.model = some k ∧ Produced g c h q k := by
  obtain ⟨u,fr,σ,p,ts,d⟩ := plan s room
  obtain ⟨ev⟩ := d.derivation room
  let k : Machine.Checked g c.model := ⟨d.source,ev⟩
  obtain ⟨cr,identity⟩ := d.crossed s room
  exact ⟨k,Machine.produce_complete k,cr,identity,u,fr,σ,p,ts,d,rfl,d.equations k rfl⟩

theorem classified (hit : classify g c = some q) :
    ∃ h k, Machine.produce g c.model = some k ∧ Produced g c h q k := by
  obtain ⟨⟨h,s⟩,room⟩ := classify_iff.mp hit
  exact ⟨h,produce s room⟩

#print axioms produce
#print axioms classified
end B1.V1.Production
