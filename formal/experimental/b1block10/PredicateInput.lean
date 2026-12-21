import PredicateDeclaration

namespace B1.V1.Methods
open Surface F0029 Receiver SetupProof Actions

variable {g : Graph} {c : _root_.Scope.Invocation} {h : Header} {q : Candidate}
  {ctx : SourceSem.Ctx} {u : Frame.Input}

-- Cross the producer's input back to the one model on the original
-- file. Equality of owner and method names alone would not do this.
theorem selectedEntries (s : Formed g c h q) (origin : Frame.selectInput g c.model = some u) :
    h.selected.entries = u.entries := by
  obtain ⟨file,rest,m,files,_,named,_,entries⟩ := (Frame.Selected.mk u origin).exact
  have present : m ∈ file.ast.items.filterMap (fun | .model a => some a | _ => none) := by
    have key : m ∈ Frame.named file.ast.items c.model := by simp [named]
    obtain ⟨x,mem,hit⟩ := List.mem_filterMap.mp key
    refine List.mem_filterMap.mpr ⟨x,mem,?_⟩
    cases x <;> try contradiction
    dsimp only at hit ⊢
    split at hit <;> first | contradiction | exact hit
  have hit := s.original
  unfold header at hit
  rw [files] at hit
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp hit
  cases rest <;> try contradiction
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  obtain ⟨_,_,tail⟩ := Option.bind_eq_some_iff.mp tail
  split at tail <;> try contradiction
  split at tail <;> try contradiction
  split at tail <;> try contradiction
  next model models =>
    erw [models] at present
    cases List.mem_singleton.mp present
    simp only [bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at tail
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,rfl⟩ := tail
    exact entries

-- A nonempty request list suffices for the last guard in remaining.
-- This does not assume that any of those references already resolves.
theorem requestsPresent (s : Formed g c h q) (crossed : Crossed g c h ctx u) :
    u.invs.isEmpty = false := by
  have layout := s.layout
  unfold Header.layout at layout
  obtain ⟨_,ok,_⟩ := Option.bind_eq_some_iff.mp layout
  have has := guard_ok.mp ok
  cases empty : u.invs.isEmpty with
  | false => rfl
  | true =>
    have no : h.inv.invariants = [] := by
      have entries := selectedEntries s crossed.origin
      unfold Header.inv _root_.Scope.inventory _root_.Scope.Inventory.invariants
        _root_.Scope.Inventory.requests
      rw [entries,Frame.Input.entries,crossed.aligned.domains,crossed.aligned.given]
      have none := List.isEmpty_iff.mp empty
      unfold Frame.Input.invs at none
      cases t : u.tail <;> rw [t] at none <;> cases none <;> cases u.assumptions <;> rfl
    rw [no] at has
    contradiction

end B1.V1.Methods
