import B1BridgeEdges

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}
variable {last : Machine.Layout} {ms : List Machine.Function} {hs : List Machine.Helper}
  {init next : Machine.Step}

abbrev reached (fr : SourceSem.Frame) (σ : State cs) :=
  SourceSem.Reachable (PreLoad.ctx fr) [record fr.state.name.text σ]

-- Cover both entire reachable sets. An equivalence restricted to a
-- supplied pair of encodings alone would leave extra states unchecked.
structure Correspondence (fr : SourceSem.Frame) (σ : State cs)
    (I : TypedTLA.Val → Prop) (R : TypedTLA.Val → TypedTLA.Val → Prop) : Prop where
  forward : ∀ v, reached fr σ v →
    ∃ r : State cs, Receiver.Matches r ∧ record fr.state.name.text r = v ∧
      TypedTLA.Reachable I R (value r)
  backward : ∀ w, TypedTLA.Reachable I R w →
    ∃ r : State cs, Receiver.Matches r ∧ value r = w ∧
      reached fr σ (record fr.state.name.text r)
  edge : ∀ r t : State cs, Receiver.Matches r → Receiver.Matches t →
    (SourceSem.Follows (PreLoad.ctx fr) (record fr.state.name.text r)
      (record fr.state.name.text t) ↔ R (value r) (value t))

theorem Pairing.reach (p : Pairing fr σ last ms hs init next) (depth : Nat) :
    Correspondence fr σ (begins init depth) (yields next depth) := by
  refine ⟨?_,?_,fun _ _ l r => p.actual l r depth⟩
  · intro v reachable
    induction reachable with
    | start mem =>
      refine ⟨σ,p.same,(List.mem_singleton.mp mem).symm,.init ?_⟩
      rw [begins,p.first]
      exact List.mem_cons_self
    | step _ step ih =>
      obtain ⟨r,same,rfl,past⟩ := ih
      obtain ⟨_,all,_,_,src,tgt⟩ := p.edges same depth
      obtain ⟨t,m,atView⟩ := (src _).mp step
      exact ⟨t,all _ m,atView,.step past (.inl ((tgt _).mpr ⟨t,m,rfl⟩))⟩
  · intro w reachable
    induction reachable with
    | init mem =>
      rw [begins,p.first] at mem
      exact ⟨σ,p.same,(List.mem_singleton.mp mem).symm,.start List.mem_cons_self⟩
    | step _ step ih =>
      rcases step with yield | stutter
      · obtain ⟨r,same,rfl,past⟩ := ih
        obtain ⟨_,all,_,_,src,tgt⟩ := p.edges same depth
        obtain ⟨t,m,atView⟩ := (tgt _).mp yield
        exact ⟨t,all _ m,atView,.step past ((src _).mpr ⟨t,m,rfl⟩)⟩
      · -- Id preserves the witness. It gives no Follows edge.
        rw [stutter]
        exact ih

theorem Correspondence.atRow {I R} (rel : Correspondence fr σ I R)
    (same : Receiver.Matches τ) :
    reached fr σ (record fr.state.name.text τ) ↔ TypedTLA.Reachable I R (value τ) := by
  constructor
  · intro ok
    obtain ⟨_,m,eq,other⟩ := rel.forward _ ok
    rw [recordInj m same eq] at other
    exact other
  · intro ok
    obtain ⟨_,m,eq,other⟩ := rel.backward _ ok
    rw [valueInj m same eq] at other
    exact other

-- The model remains conditional. The source size is the depth already
-- used by both Checked equations. No assumed safety or fault exclusion.
theorem Pairing.checked {name} (p : Pairing fr σ last ms hs init next)
    (k : Machine.Checked g name) (entry : k.source.plan.init = init)
    (step : k.source.plan.next = next) (empty : k.source.plan.constants = []) :
    Correspondence fr σ k.model.Init k.model.Next := by
  have beginsEq : k.source.starts = begins init k.source.size := by
    unfold Machine.Source.starts Machine.Source.initial Machine.Source.entry
    rw [empty,List.foldr_nil,entry]
    rfl
  have yieldsEq : k.source.follows = yields next k.source.size := by
    unfold Machine.Source.follows Machine.Source.successors
    rw [step]
    rfl
  rw [k.starts,k.follows,beginsEq,yieldsEq]
  exact p.reach _

#print axioms Pairing.reach
#print axioms Correspondence.atRow
#print axioms Pairing.checked
end B1.V1.Bridge
