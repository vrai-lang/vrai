import RenameRepresentative

/-!
# A concrete key and the retained states

Take one permutation per factor, then the first result in the Lean
ordering. Every candidate is a finite composition. Even if we left
out some compositions this would affect only the amount of reduction.
-/

namespace F0.V11.Rename

def combinations : List Factor → V → List V
  | [], v => [v]
  | a :: tail, v => (perms a.2.1).flatMap fun σ =>
    combinations tail (a.2.2.ren (act σ) v)

theorem combination_image {fs ls x y} (sub : ∀ a ∈ ls, a ∈ fs)
    (m : y ∈ combinations ls x) : Image fs x y := by
  induction ls generalizing x with
  | nil =>
    rw [combinations, List.mem_singleton] at m
    exact ⟨_, .identity, m.symm⟩
  | cons a ls ih =>
    rw [combinations] at m
    obtain ⟨σ, s, e⟩ := List.mem_flatMap.mp m
    have move : Move fs (a.2.2.ren (act σ)) :=
      ⟨a, sub _ List.mem_cons_self, σ, mem_perms.mp s, rfl⟩
    exact Image.trans ⟨_, .apply .identity move, rfl⟩ (ih (List.forall_mem_cons.mp sub).2 e)

def keyOf (fs : List Factor) (v : V) : V :=
  match toSet (combinations fs v) with
  | [] => v
  | x :: _ => x

theorem key_image (fs v) : Image fs v (keyOf fs v) := by
  unfold keyOf
  split
  · exact ⟨_, .identity, rfl⟩
  · rename_i x xs e
    exact combination_image (ls := fs) (fun _ h => h) (mem_toSet.mp (by rw [e]; simp))

/-- Membership in every generated layer is a witness of reachability.
Closure is a separate obligation, checked after construction. -/
def keep (key : V → V) : List V → List V
  | [] => []
  | x :: xs =>
    let rest := keep key xs
    if mem (key x) (rest.map key) then rest else x :: rest

theorem kept_mem {key x xs} (m : x ∈ keep key xs) : x ∈ xs := by
  induction xs with
  | nil => exact m
  | cons v vs ih =>
    rw [keep] at m
    dsimp only at m
    split at m
    · exact List.mem_cons_of_mem _ (ih m)
    · rcases List.mem_cons.mp m with e | h
      · exact List.mem_cons.mpr (.inl e)
      · exact List.mem_cons_of_mem _ (ih h)

def layer (q : Program) (key : V → V) : Nat → List V
  | 0 => keep key q.starts
  | k+1 =>
    let vs := layer q key k
    keep key (vs ++ vs.flatMap q.edges)

theorem real {q key k x} (m : x ∈ layer q key k) : Reached q x := by
  induction k generalizing x with
  | zero => exact .start (kept_mem (key := key) m)
  | succ k ih =>
    rw [layer] at m
    rcases List.mem_append.mp (kept_mem m) with l | r
    · exact ih l
    · obtain ⟨_, v, e⟩ := List.mem_flatMap.mp r
      exact .step (ih v) e

def closedKeys (q : Program) (key : V → V) (vs : List V) : Bool :=
  let found := fun x => mem (key x) (vs.map key)
  q.starts.all found && vs.all (fun v => (q.edges v).all found)

theorem complete_layer {q key k} (h : closedKeys q key (layer q key k) = true) :
    Complete q key (· ∈ layer q key k) := by
  have found : ∀ x, mem (key x) ((layer q key k).map key) = true →
      ∃ y ∈ layer q key k, key x = key y := by
    intro x e
    obtain ⟨y, m, same⟩ := List.mem_map.mp (mem_iff.mp e)
    exact ⟨y, m, same.symm⟩
  simp only [closedKeys, Bool.and_eq_true, List.all_eq_true] at h
  exact ⟨fun _ m => real m, fun v m => found v (h.1 v m),
    fun v m u e => found u (h.2 v m u e)⟩

theorem layer_observations {q fs k} (laws : Laws q fs)
    (h : closedKeys q (keyOf fs) (layer q (keyOf fs) k) = true) (d) :
    (∃ x, Reached q x ∧ q.diagnostic x = d) ↔
      ∃ y ∈ layer q (keyOf fs) k, q.diagnostic y = d :=
  observations laws (imageKey laws fun x _ => key_image fs x) (complete_layer h) d

/-- A counterexample to identifying every state with an initial one. -/
def leavesStart (q : Program) : Bool :=
  q.starts.any fun v => (q.edges v).any fun u => !mem u q.starts

theorem badKey {q fs} (laws : Laws q fs) (leaves : leavesStart q = true) (z : V) :
    ¬ Separates q fs (fun _ => z) := by
  intro bad
  obtain ⟨x, m, e⟩ := List.any_eq_true.mp leaves
  obtain ⟨y, edge, absent⟩ := List.any_eq_true.mp e
  obtain ⟨_, p, rfl⟩ := bad x (.start m) y (.step (.start m) edge) rfl
  rw [mem_iff.mpr ((product laws p).starts x m)] at absent
  cases absent

end F0.V11.Rename
