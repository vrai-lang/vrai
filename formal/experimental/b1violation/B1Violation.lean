import B1ViolationPath

namespace B1.V1.Violation
open Surface F0029 Receiver SetupProof Production Safety

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {u : Frame.Input} {fr : SourceSem.Frame} {σ row : State (columns h.state)}
  {p : Machine.Program} {ts : List Machine.Term} {k : Machine.Checked g c.model}

variable {i j : Nat} {a b : String} {tr : List TypedTLA.Val} {ss : List SourceSem.Val}

-- Retain the witness that resolved the original occurrence, including
-- the exact source frame and plan for this very Checked model.
def Located (h : Header) (q : Candidate) (c : _root_.Scope.Invocation)
    (k : Machine.Checked g c.model) (i j : Nat) (a b : String) : Prop :=
  ∃ u fr σ p ts, ∃ d : Plan g c h q u fr σ p ts,
    k.source = d.source ∧ Site h q u fr k i j a b

theorem produced (s : Formed g c h q) (room : Within q.cost)
    (accepted : Finite.accepts k (.failure (.invariant i j a b) tr) = true) :
    Located h q c k i j a b ∧ ∃ ss, Projects (columns h.state) h.state.name.text tr ss ∧
      SourceSem.checkReplay g c.model ss (.predicateFalse j) = true := by
  obtain ⟨other,hit,ready,u,fr,σ,p,ts,d,same,links,first,_,paired⟩ := Production.starts s room
  have eq := Option.some.inj (hit.symm.trans (Machine.produce_complete k))
  subst other
  have rel := paired.checked k rfl rfl links.constants
  obtain ⟨site,path⟩ := reconstruct d links.plan first rel ready accepted
  exact ⟨⟨u,fr,σ,p,ts,d,same,site⟩,path⟩

-- The source path is fixed by the supplied projections. A successful
-- path does not replace the separate agreement on engine fault order.
structure Exact (h : Header) (q : Candidate) (c : _root_.Scope.Invocation)
    (k : Machine.Checked g c.model) (i j : Nat) (a b : String)
    (tr : List TypedTLA.Val) (ss : List SourceSem.Val) : Prop where
  site : Located h q c k i j a b
  identity : Projects (columns h.state) h.state.name.text tr ss
  path : SourceSem.Replay g c.model ss (.predicateFalse j)
  checked : SourceSem.checkReplay g c.model ss (.predicateFalse j) = true
  engine : SourceSem.checkReported g c.model ss (.predicateFalse j) = true ↔
    SourceSem.agreeAt g c.model ss = true

theorem supplied (s : Formed g c h q) (room : Within q.cost)
    (accepted : Finite.accepts k (.failure (.invariant i j a b) tr) = true)
    (identity : Projects (columns h.state) h.state.name.text tr ss) :
    Exact h q c k i j a b tr ss := by
  obtain ⟨site,_,matchRows,replay⟩ := produced s room accepted
  rw [matchRows.unique identity] at replay
  exact ⟨site,identity,SourceSem.checkReplay_sound replay,replay,by
    simp only [SourceSem.checkReported_iff,replay,true_and]⟩

#print axioms produced
#print axioms supplied
end B1.V1.Violation
