import Pipeline.Constrained

namespace Pipeline.Witness

open TypedTLA

def clean (M : Model) (tr : List Val) : Bool :=
  M.assumes.all (fun φ => isTrue (M.ev (fun _ => none) φ)) &&
  !(M.evA (fun _ => none) M.init).2 &&
  tr.tail.all (fun s => !(M.evA (Model.env s) M.next).2)

def replayNamedInvC (M : Model) (tr : List Val) (i : Nat) : Bool :=
  clean M tr && isTraceCB M tr &&
    match tr.head?, M.invs[i]? with
    | some s, some φ =>
      match M.ev (Model.env s) φ with
      | .ok (.bool false) => true
      | _ => false
    | _, _ => false

theorem replayNamedInvC_sound {M : Model} {tr : List Val} {i : Nat}
    (h : replayNamedInvC M tr i = true) :
    clean M tr = true ∧ IsTraceC M tr ∧
    (∃ s φ, tr.head? = some s ∧ M.invs[i]? = some φ ∧
      M.ev (Model.env s) φ = .ok (.bool false)) ∧ ¬ SafeC M := by
  simp only [replayNamedInvC, Bool.and_eq_true] at h
  obtain ⟨⟨hc, ht⟩, hf⟩ := h
  refine ⟨hc, isTraceCB_sound ht, ?_⟩
  split at hf
  · next s φ hs hp =>
    split at hf
    · next he =>
      refine ⟨⟨s, φ, hs, hp, he⟩, replayC_refutes (tr := tr) ?_⟩
      have bad : M.invs.all (fun e => isTrue (M.ev (Model.env s) e)) = false := by
        apply Bool.eq_false_iff.2
        intro hall
        have hh := List.all_eq_true.1 hall φ (List.mem_of_getElem? hp)
        rw [he] at hh
        cases hh
      simp [replayC, ht, hs, localCB, bad]
    · cases hf
  · cases hf

end Pipeline.Witness
