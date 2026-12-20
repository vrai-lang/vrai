import InstanceSignatures

/- Install the specifications of this root file even when the selected
model has no spec entry. The reader may inspect the same file for a
different selector. Duplicates must fail the precondition. -/
namespace F0029.Instance.Calls
open _root_.Surface _root_.Surface.Check

def specs (xs : List Item) : List SpecItem := xs.filterMap fun
  | .spec sp => some sp
  | _ => none

def specKey (sp : SpecItem) := sp.name.text

def register (s : St) (sp : SpecItem) :=
  {s with specs := s.specs.insert (specKey sp) (sp,0)}

theorem register_frame (ps : List SpecItem) (s : St) :
    let last := ps.foldl register s
    last = {s with specs := last.specs} := by
  induction ps generalizing s with
  | nil => rfl
  | cons p ps ih => exact ih (register s p)

theorem spec_pass (s : St) (one : s.units.size = 1) (root : s.units[0]!.pre = "")
    (empty : s.specs = {}) (unique : ((specs s.units[0]!.file.items).map specKey).Nodup) :
    declareSpecs.run s = .ok ((), (specs s.units[0]!.file.items).foldl register s) := by
  unfold declareSpecs
  rw [StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  rw [one,show List.range 1 = [0] from rfl,List.forIn_cons,StateT.run_bind,StateT.run_bind,
    StateT.run_bind,StateT.run_get,pure_bind]
  dsimp only
  generalize eq : (fun (i : Item) (_ : PUnit) => _) = step
  have loop (xs : List Item) (st : St) (nd : ((specs xs).map specKey).Nodup)
      (free : ∀ x ∈ (specs xs).map specKey, st.specs.contains x = false) :
      (forIn xs PUnit.unit step).run st = .ok (.unit,(specs xs).foldl register st) := by
    induction xs generalizing st with
    | nil => rfl
    | cons i xs ih =>
      rw [List.forIn_cons,StateT.run_bind]
      by_cases h : ∃ p, i = .spec p
      case neg =>
        have skip : (step i .unit).run st = .ok (.yield .unit,st) ∧
            specs (i :: xs) = specs xs := by
          rw [← eq]
          cases i <;> first | exact ⟨rfl,rfl⟩ | exact False.elim (h ⟨_,rfl⟩)
        rw [skip.1]
        rw [skip.2] at nd free ⊢
        exact ih st nd free
      obtain ⟨p,rfl⟩ := h
      have head : specs (.spec p :: xs) = p :: specs xs := rfl
      rw [head,List.map_cons,List.nodup_cons] at nd
      rw [head,List.map_cons] at free
      obtain ⟨available,tail⟩ := List.forall_mem_cons.mp free
      have next : ∀ x ∈ (specs xs).map specKey, (register st p).specs.contains x = false := by
        intro x hx
        have ne : specKey p ≠ x := fun h => nd.1 (h.symm ▸ hx)
        simp [register,Std.HashMap.contains_insert,ne,tail x hx]
      have pass : (step (.spec p) .unit).run st = .ok (.yield .unit,register st p) := by
        rw [← eq]
        simp only [StateT.run_bind,StateT.run_get,pure_bind,root,String.empty_append,
          show st.specs.contains p.name.text = false from available,Bool.false_eq_true,↓reduceIte]
        rfl
      rw [pass]
      exact ih _ nd.2 next
  rw [StateT.run_bind,loop _ s unique (by simp [empty])]
  rfl

run_cmd Induction.audit ``spec_pass
end F0029.Instance.Calls
