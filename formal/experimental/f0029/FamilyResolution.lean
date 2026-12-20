import Surface.Check.Model

/- Direct models in a file with possibly many other models. The production
resolver must retain the target's exact entry list, including its order.
Adapt the two loop invariants from FragmentRequests.resolve_one (#248)
to separate file-wide uniqueness from the selected model's slots. -/
namespace F0029.Family
open _root_.Surface
open Check (modelKey)

private theorem collect {α : Type} (key : α → String) {xs : List α}
    (nd : (xs.map key).Nodup)
    (step : α → List String → Except Check.Diag (ForInStep (List String)))
    (add : ∀ x acc, key x ∉ acc → step x acc = .ok (.yield (key x :: acc)))
    (acc : List String) (fresh : ∀ x ∈ xs, key x ∉ acc) :
    forIn xs acc step = .ok ((xs.map key).reverse ++ acc) := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨new,rest⟩ := List.forall_mem_cons.mp fresh
    rw [List.forIn_cons,add x acc new]
    simp only [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih tail
    intro y hy
    rw [List.mem_cons,not_or]
    exact ⟨fun eq => head (List.mem_map.mpr ⟨y,hy,eq⟩),rest y hy⟩

private abbrev Slots := List (String × Nat)
private abbrev Table := Array ModelEntry × Slots

-- Only the first projection escapes the resolver. No slot can be
-- overwritten within one layer with pairwise different keys.
private theorem store {xs : List ModelEntry} (nd : (xs.map modelKey).Nodup)
    (step : ModelEntry → Table → Except Check.Diag (ForInStep Table))
    (add : ∀ x a ks, ks.lookup (modelKey x) = none →
      step x (a,ks) = .ok (.yield (a.push x,ks ++ [(modelKey x,a.size)])))
    (a : Array ModelEntry) (ks : Slots)
    (fresh : ∀ x ∈ xs, ks.lookup (modelKey x) = none) :
    ∃ final, forIn xs (a,ks) step = .ok (a ++ xs.toArray,final) := by
  induction xs generalizing a ks with
  | nil => exact ⟨ks,by simp [List.forIn_nil]; rfl⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.nodup_cons.mp nd
    obtain ⟨new,rest⟩ := List.forall_mem_cons.mp fresh
    rw [List.forIn_cons,add x a ks new]
    have more : ∀ y ∈ xs, (ks ++ [(modelKey x,a.size)]).lookup (modelKey y) = none := by
      intro y hy
      have ne : modelKey y ≠ modelKey x := fun eq => head (List.mem_map.mpr ⟨y,hy,eq⟩)
      simp [List.lookup_append,rest y hy,List.lookup,beq_eq_false_iff_ne.mpr ne]
    simpa [Array.push_append,bind,Except.bind] using ih tail (a.push x) _ more

theorem resolve {f : File} {name : String} {m : ModelItem}
    (unique : ((Effects.models f).map (·.name.text)).Nodup)
    (found : (Effects.models f).find? (·.name.text == name) = some m)
    (base : m.base = none) (slots : (m.entries.map modelKey).Nodup) :
    Check.resolveModel f name = .ok ⟨m.name,m.span,m.entries⟩ := by
  unfold Check.resolveModel
  generalize hx : f.items.filterMap (fun | .model m => some m | _ => none) = ms
  have models : Effects.models f = ms := hx
  rw [models] at unique found
  dsimp only
  rw [collect _ unique]
  · simp only [found]
    rw [Std.Legacy.Range.forIn_eq_forIn_range']
    rw [show ([:checkDepth] : Std.Legacy.Range).size = 99999 + 1 by decide,List.range'_succ]
    simp only [List.forIn_cons,List.forIn_nil,bind,Except.bind,pure,Except.pure,base,
      ↓reduceIte,List.reverse_singleton]
    rw [collect _ slots]
    · simp only [List.lookup_nil,ite_self]
      generalize put : (fun (_ : ModelEntry) (_ : Table) => _) = step
      have add : ∀ x a ks, ks.lookup (modelKey x) = none →
          step x (a,ks) = .ok (.yield (a.push x,ks ++ [(modelKey x,a.size)])) := by
        intro x a ks fresh
        rw [← put]
        simp only [fresh]
      obtain ⟨_,stored⟩ := store slots step add #[] [] (by simp)
      rw [stored]
      simp
    · intro e a fresh
      simp [fresh]
    · simp
  · intro x a fresh
    simp [fresh,pure,Except.pure]
  · simp

end F0029.Family
