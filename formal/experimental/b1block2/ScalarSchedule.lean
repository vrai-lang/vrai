import ScalarAdmission
import B1Cross

namespace B1.V1
open Surface

private theorem collect (fs : List FnItem) : globals (fs.map Item.fn) = fs := by
  induction fs <;> simp_all [globals]

private theorem skip (xs : List Item) (p : Item → Bool) (off : ∀ f, p (.fn f) = false) :
    globals (xs.filter p) = [] := by
  simp [globals]
  intro a _ h
  cases a <;> simp_all

theorem free_order (h : Header) : globals (schedule h).items = globals h.items := by
  have app (xs ys) : globals (xs ++ ys) = globals xs ++ globals ys :=
    List.filterMap_append
  simp only [schedule,app,collect]
  rw [skip _ _ (fun _ => rfl),List.append_nil]

-- The methods see all helpers, even if the impl splits the free list.
theorem impl_placement (h : Header) (pre post : List Item) (i : ImplItem) (fs : List FnItem) :
    Lex.resolveAll (schedule {h with items := pre ++ .impl i :: fs.map Item.fn ++ post}) =
    Lex.resolveAll (schedule {h with items := pre ++ fs.map Item.fn ++ .impl i :: post}) := by
  have gone (p : Item → Bool) (off : ∀ f, p (.fn f) = false) : (fs.map Item.fn).filter p = [] := by
    induction fs <;> simp_all
  simp [schedule,globals,List.filter_append,List.append_assoc]
  rw [gone _ (fun _ => rfl)]
  simp

theorem crossing {g c q} (spec : Spec g c q)
    (agree : agrees g c.model q.reading.layout = true) :
    cross g c q.reading.layout = true ∧ Agreement g c.model q.reading.layout := by
  obtain ⟨_,h⟩ := spec.1
  exact ⟨by simp [cross,h.original,h.layout,agree],sound agree⟩

end B1.V1
