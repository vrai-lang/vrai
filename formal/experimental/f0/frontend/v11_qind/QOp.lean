import QType

namespace F0.V11.QInd.Typed
open Sym
open SourceSem (Res)

def ops (go : Need → Core → Bool) : Need → Op → List Core → Bool
  | .boolean, .not, [a] => go .boolean a
  | .boolean, .isEmpty, [a] => go (.list .any) a
  | .boolean, .subset, [a,b]
  | .list .any, .union, [a,b]
  | .list .any, .diff, [a,b]
  | .list .any, .inter, [a,b] => go (.list .any) a && go (.list .any) b
  | .list e, .toSet, [a] => go (.list e) a
  | .list .any, .flatten, [a] => go (.list .lists) a
  | _,_,_ => false

theorem ops_sound {ρ go} {ev : Core → Res V} {t o args}
    (ih : ∀ {u a}, go u a = true → Gives ρ u (ev a))
    (ok : ops go t o args = true) : Gives ρ t ((evals ev args).bind (apply o)) := by
  unfold ops at ok
  split at ok <;> try contradiction
  · obtain ⟨b,h⟩ := bool_gives (ih ok)
    rw [evals_cons,h]
    exact ⟨_,rfl,_,rfl⟩
  · obtain ⟨xs,h,_⟩ := list_gives (ih ok)
    rw [evals_cons,h]
    exact ⟨_,rfl,_,rfl⟩
  all_goals try
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨xs,hx,_⟩ := list_gives (ih l)
    obtain ⟨ys,hy,_⟩ := list_gives (ih r)
    rw [evals_cons,evals_cons,hx,hy]
    first
    | exact ⟨_,rfl,_,rfl⟩
    | exact ⟨_,rfl,_,rfl,fun _ _ => trivial⟩
  · obtain ⟨xs,h,m⟩ := list_gives (ih ok)
    rw [evals_cons,h]
    exact ⟨_,rfl,toSet xs,rfl,fun _ a => m _ (mem_toSet.mp a)⟩
  · obtain ⟨xs,h,m⟩ := list_gives (ih ok)
    obtain ⟨ys,hy⟩ := flat_some (xs := xs) m
    rw [evals_cons,h]
    change Gives _ _ (opFlatten xs)
    rw [opFlatten,hy]
    exact ⟨_,rfl,_,rfl,fun _ _ => trivial⟩

end F0.V11.QInd.Typed
