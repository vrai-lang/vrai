import FamilyRecursion
namespace F0029.RustSearch.Kernel.Plain
open _root_.Surface _root_.Surface.Check Family.Decl
open Pipeline.Surface.Tr.Fragment (headerKey)
set_option Elab.async false
set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

abbrev Edge := String × String
abbrev GraphMap := Std.HashMap String (List String)

def add (g : GraphMap) (e : Edge) : GraphMap :=
  g.insert e.1 (g.getD e.1 [] ++ [e.2])

def suffix (es : List Edge) (a : String) :=
  es.filterMap (fun (k,v) => if k = a then some v else none)

theorem lookup (es : List Edge) (g : GraphMap) (a : String) :
    (es.foldl add g).getD a [] = g.getD a [] ++ suffix es a := by
  induction es generalizing g with
  | nil => simp [suffix]
  | cons e es ih =>
    rw [List.foldl_cons,ih]
    by_cases eq : e.1 = a <;>
      simp [suffix,add,Std.HashMap.getD_eq_getD_getElem?,Std.HashMap.getElem?_insert,eq]

def traversal (es : List Edge) (k : Nat) : Bool :=
  es.all fun e => Safe (suffix es) e.1 k [] (suffix es e.1)

theorem acyclic {s : St} {es : List Edge} {k : Nat}
    (graph : s.refs = es.foldl add {}) (pos : 0 < k) (le : k ≤ checkDepth)
    (ok : traversal es k = true) : Acyclic s := by
  have eq : edges s = suffix es := by
    funext a
    simp [edges,graph,lookup]
  intro a _ _ _
  refine ⟨k,le,?_⟩
  rw [eq]
  by_cases has : a ∈ es.map Prod.fst
  · obtain ⟨e,mem,rfl⟩ := List.mem_map.mp has
    exact List.all_eq_true.mp ok _ mem
  have empty : suffix es a = [] := by
    unfold suffix
    apply List.filterMap_eq_nil_iff.mpr
    intro e mem
    simp [show e.1 ≠ a from fun h => has (List.mem_map.mpr ⟨e,mem,h⟩)]
  rw [empty]
  cases k with
  | zero => contradiction
  | succ => rfl

end F0029.RustSearch.Kernel.Plain
