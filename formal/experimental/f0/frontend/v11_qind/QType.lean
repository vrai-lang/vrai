import QActions

/-!
A state predicate need only return a Boolean. Checking this with the ordinary
evaluator can split on every cell read by independent comprehensions. Instead
check a small result type for each subexpression. In a collection, the union
of possible inputs suffices. Order, multiplicity and even presence may vary.
-/
namespace F0.V11.QInd.Typed
open Sym
open SourceSem (Res)

inductive Entries where
  | any
  | lists
  | among (xs : List Sv)

inductive Need where
  | boolean
  | list (e : Entries)

def Entries.Allows (ρ : Nat → V) : Entries → V → Prop
  | .any, _ => True
  | .lists, v => ∃ xs, v = .list xs
  | .among ss, v => v ∈ insts ρ ss

def Need.Has (ρ : Nat → V) : Need → V → Prop
  | .boolean, v => ∃ b, v = .bool b
  | .list e, v => ∃ xs, v = .list xs ∧ ∀ x ∈ xs, e.Allows ρ x

def Gives (ρ : Nat → V) (t : Need) (r : Res V) := ∃ v, r = .ok v ∧ t.Has ρ v

def Entries.test (c : Cube) (s : Sv) : Entries → Bool
  | .any => true
  | .lists => match s.head c with
    | .list _ | .val (.list _) => true
    | .cell i => match nth c.doms i with
      | some (.fin vs) => vs.all fun | .list _ => true | _ => false
      | _ => false
    | _ => false
  | .among ss => ss.any (c.equal s)

theorem entry_sound {c : Cube} {ρ s e} (sat : c.Sat ρ) (ok : Entries.test c s e = true) :
    e.Allows ρ (s.inst ρ) := by
  cases e with
  | any => trivial
  | among ss =>
    obtain ⟨x,m,h⟩ := List.any_eq_true.mp ok
    rw [Entries.Allows, equal_sound sat h, insts_map]
    exact List.mem_map_of_mem m
  | lists =>
    rw [Entries.Allows, ← head_inst sat]
    simp only [Entries.test] at ok
    split at ok <;> try contradiction
    · rename_i eq; rw [eq]; exact ⟨_,rfl⟩
    · rename_i eq; rw [eq]; exact ⟨_,rfl⟩
    · rename_i i eq
      split at ok <;> try contradiction
      rename_i vs d
      have a := List.all_eq_true.mp ok _ (sat.1 _ _ d)
      rw [eq]
      change ∃ xs, ρ i = .list xs
      cases h : ρ i <;> rw [h] at a <;> first | exact ⟨_,rfl⟩ | contradiction

def Need.test (c : Cube) (s : Sv) : Need → Bool
  | .boolean => s.boolean c
  | .list e => match s.elems c with
    | some ss => ss.all fun a => e.test c a
    | none => match e with
      | .any => Entries.lists.test c s
      | _ => false

theorem type_sound {c : Cube} {ρ s t} (sat : c.Sat ρ) (ok : Need.test c s t = true) :
    t.Has ρ (s.inst ρ) := by
  cases t with
  | boolean => exact boolean_sound sat ok
  | list e =>
    simp only [Need.test] at ok
    split at ok
    · rename_i ss a
      refine ⟨_,elems_sound sat a,?_⟩
      rw [insts_map]
      intro x m
      obtain ⟨u,hu,rfl⟩ := List.mem_map.mp m
      exact entry_sound sat (List.all_eq_true.mp ok u hu)
    · cases e <;> try contradiction
      obtain ⟨xs,eq⟩ := entry_sound (e := .lists) sat ok
      exact ⟨xs,eq,fun _ _ => trivial⟩

theorem bool_gives {ρ r} (h : Gives ρ .boolean r) : ∃ b, r = .ok (.bool b) := by
  obtain ⟨v,e,b,rfl⟩ := h
  exact ⟨_,e⟩

theorem list_gives {ρ r e} (h : Gives ρ (.list e) r) :
    ∃ xs, r = .ok (.list xs) ∧ ∀ x ∈ xs, Entries.Allows ρ e x := by
  obtain ⟨v,eq,xs,rfl,m⟩ := h
  exact ⟨_,eq,m⟩

theorem flat_some : ∀ {xs}, (∀ x ∈ xs, ∃ vs, x = V.list vs) → ∃ ys, flat xs = some ys
  | [], _ => ⟨_,rfl⟩
  | _ :: _, h => by
    obtain ⟨_,rfl⟩ := h _ List.mem_cons_self
    obtain ⟨ys,eq⟩ := flat_some fun _ m => h _ (List.mem_cons_of_mem _ m)
    rw [flat,eq]
    exact ⟨_,rfl⟩

theorem gathers {ρ e f} : ∀ {xs}, (∀ x ∈ xs, Gives ρ (.list e) (f x)) →
    ∃ ys, gather f xs = .ok ys ∧ ∀ y ∈ ys, Entries.Allows ρ e y
  | [], _ => ⟨[],rfl, by simp⟩
  | _ :: _, h => by
    obtain ⟨us,head,all⟩ := list_gives (h _ List.mem_cons_self)
    obtain ⟨vs,tail,rest⟩ := gathers fun _ m => h _ (List.mem_cons_of_mem _ m)
    refine ⟨us ++ vs, by rw [gather,head]; simp [tail],?_⟩
    intro y m
    exact (List.mem_append.mp m).elim (all y) (rest y)

end F0.V11.QInd.Typed
