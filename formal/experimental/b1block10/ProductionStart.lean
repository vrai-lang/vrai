import ProductionChecked
import B1BridgeReady

-- Separate downstream composition. ProductionChecked imports no bridge modules.
namespace B1.V1.Production
open Surface F0029 Receiver SetupProof

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ : State (columns h.state)}
  {p : Machine.Program} {last : Machine.Layout} {ts : List Machine.Term}

theorem Plan.pairing (d : Plan g c h q u fr σ p ts) (s : Formed g c h q)
    (room : Within q.cost) :
    ∃ l, Bridge.Pairing fr σ l p.methods [] p.init p.next := by
  obtain ⟨_,l,_,done,read⟩ := d.inline.2
  obtain ⟨xs,other,src,pass,cut,pair⟩ := Actions.fromFrame s room d.load.ready (Production.crossed d.load)
  -- A different last layout would allow unrelated actions with the same names.
  have eq := Except.ok.inj (done.firstPass.symm.trans pass.firstPass)
  cases (Prod.mk.inj eq).1
  have origin : Bridge.Origin g c h q u fr σ xs l :=
    ⟨d.load,Bridge.singleton s room d.load,src,pass,cut,pair⟩
  obtain ⟨i,n,both⟩ := origin.plans p.methods []
  have hi := Option.some.inj (read.init.read.symm.trans both.initial.read)
  have hn := Option.some.inj (read.next.read.symm.trans both.transition.read)
  have init : p.init = i := congrArg Machine.Helper.body hi
  have next : p.next = n := congrArg Machine.Helper.body hn
  subst i n
  exact ⟨l,both⟩

theorem starts (s : Formed g c h q) (room : Within q.cost) :
    ∃ k, Machine.produce g c.model = some k ∧ Finite.ready k = true ∧
      ∃ u fr σ p ts, ∃ d : Plan g c h q u fr σ p ts,
        k.source = d.source ∧ Equations (c := c) h q fr p k ∧
        k.model.evA (fun _ => none) k.model.init = ([value σ],false) ∧
        ∃ l, Bridge.Pairing fr σ l p.methods [] k.source.plan.init k.source.plan.next := by
  obtain ⟨k,hit,_,_,u,fr,σ,p,ts,d,same,e⟩ := produce s room
  obtain ⟨l,pair⟩ := d.pairing s room
  refine ⟨k,hit,pair.ready k e.init e.constants e.assumptions,u,fr,σ,p,ts,d,same,e,
    pair.checkedInit k e.init e.constants,l,?_⟩
  rw [e.init,e.next]; exact pair

#print axioms starts
end B1.V1.Production
