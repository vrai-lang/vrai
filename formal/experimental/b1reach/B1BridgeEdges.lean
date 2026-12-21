import B1BridgeStart
import ModelMeaning

namespace B1.V1.Bridge
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {fr : SourceSem.Frame} {u : Frame.Input} {cs : Columns} {σ τ : State cs}
variable {last : Machine.Layout} {ms : List Machine.Function} {hs : List Machine.Helper}
  {init next : Machine.Step}

theorem memDedup (x : SourceSem.Val) (xs) : x ∈ SourceSem.dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [SourceSem.dedup]
  | cons y ys ih =>
    by_cases eq : x = y <;> simp [SourceSem.dedup,eq,ih]

def begins (init : Machine.Step) (depth : Nat) (v : TypedTLA.Val) : Prop :=
  v ∈ (init.run depth (fun _ => none)).1

-- An actual yield. Stuttering is a rule of TypedTLA.Reachable only.
def yields (next : Machine.Step) (depth : Nat) (v w : TypedTLA.Val) : Prop :=
  w ∈ (next.run depth (Machine.Source.bind v)).1

-- Keep the common raw candidate list and fault bit. Only the membership
-- equivalence below forgets duplicates. No fault-free premise is needed.
theorem Pairing.edges {row : State cs} (p : Pairing fr row last ms hs init next)
    (same : Receiver.Matches σ) (depth : Nat) :
    ∃ rows : List (State cs),
      (∀ r ∈ rows, Receiver.Matches r) ∧
      SourceSem.step (PreLoad.ctx fr) (record fr.state.name.text σ) =
        .done (rows.map (record fr.state.name.text)) (next.run depth (ambient σ)).2 ∧
      (next.run depth (ambient σ)).1 = rows.map value ∧
      (∀ v, SourceSem.Follows (PreLoad.ctx fr) (record fr.state.name.text σ) v ↔
        ∃ r ∈ rows, record fr.state.name.text r = v) ∧
      (∀ w, yields next depth (value σ) w ↔ ∃ r ∈ rows, value r = w) := by
  obtain ⟨rows,all,src,tgt⟩ := p.transition.run σ same depth
  change SourceSem.step (PreLoad.ctx fr) (record fr.state.name.text σ) =
    .done (rows.map (record fr.state.name.text)) (next.run depth (ambient σ)).2 at src
  refine ⟨rows,all,src,tgt,?_,?_⟩
  · intro v
    rw [SourceSem.Follows,SourceSem.successors,src]
    exact (memDedup _ _).trans List.mem_map
  · intro w
    change w ∈ (next.run depth (ambient σ)).1 ↔ _
    rw [tgt,List.mem_map]

theorem Pairing.actual {row : State cs} (p : Pairing fr row last ms hs init next)
    (l : Receiver.Matches σ) (r : Receiver.Matches τ) (depth : Nat) :
    SourceSem.Follows (PreLoad.ctx fr) (record fr.state.name.text σ)
      (record fr.state.name.text τ) ↔ yields next depth (value σ) (value τ) := by
  obtain ⟨_,all,_,_,src,tgt⟩ := p.edges l depth
  rw [src,tgt]
  constructor
  · rintro ⟨t,m,eq⟩
    exact ⟨t,m,congrArg value (recordInj (all t m) r eq)⟩
  · rintro ⟨t,m,eq⟩
    exact ⟨t,m,congrArg (record _) (valueInj (all t m) r eq)⟩

#print axioms memDedup
#print axioms Pairing.edges
#print axioms Pairing.actual
end B1.V1.Bridge
