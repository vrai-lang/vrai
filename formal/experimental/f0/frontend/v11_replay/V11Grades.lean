import V11Joint
import V11StabilizationQuote

/-! A single slot can carry both a target state and its proposed rank.
The table is untrusted, including its order. Even two copies of one state
with different ranks must give the original stabilization certificate. -/

namespace F0.V11.Replay.Graded
open Stabilization

def tag (v : V) (n : Nat) := V.con n [v]

def state : V → V
  | .con _ [v] => v
  | v => v

def height : V → Nat
  | .con n [_] => n
  | _ => 0

def erase : Tree → Tree
  | .leaf => .leaf
  | .node l u r => .node (erase l) (state u) (erase r)

theorem mem_erase {v : V} {t : Tree} :
    (erase t).Mem v ↔ ∃ u, t.Mem u ∧ state u = v := by
  induction t with
  | leaf => simp [erase, Tree.Mem]
  | node l u r il ir =>
    simp only [erase, Tree.Mem, il, ir]
    constructor
    · rintro (⟨w, m, eq⟩ | eq | ⟨w, m, eq⟩)
      · exact ⟨w, .inl m, eq⟩
      · exact ⟨u, .inr (.inl rfl), eq.symm⟩
      · exact ⟨w, .inr (.inr m), eq⟩
    · rintro ⟨w, m | rfl | m, eq⟩
      · exact .inl ⟨w, m, eq⟩
      · exact .inr (.inl eq.symm)
      · exact .inr (.inr ⟨w, m, eq⟩)

/- The rank used in the original theorem assigns the least proposed
height at each state. No map lookup is performed during reduction. -/
private def assign (v : V) (n : Nat) : Rank → Rank
  | .leaf => .node .leaf v n .leaf
  | .node l w a r => match v.cmp w with
    | .lt => .node (assign v n l) w a r
    | .eq => .node l w n r
    | .gt => .node l w a (assign v n r)

private theorem find_assign {v w n r} :
    (assign v n r).find w = if w.same v then some n else r.find w := by
  by_cases e : w = v
  · subst w
    simp only [same_iff.mpr rfl, ite_true]
    induction r with
    | leaf => simp [assign, Map.find, cmp_refl]
    | node l x a r il ir =>
      cases h : v.cmp x <;> simp [assign, Map.find, h, il, ir]
  · have ne : w.same v = false := Bool.eq_false_iff.mpr (fun h => e (same_iff.mp h))
    simp only [ne, Bool.false_eq_true, ite_false]
    induction r with
    | leaf =>
      have h : w.cmp v ≠ .eq := fun h => e (cmp_eq.mp h)
      cases k : w.cmp v <;> simp_all [assign, Map.find]
    | node l x a r il ir =>
      cases h : v.cmp x <;> cases k : w.cmp x <;> simp [assign, Map.find, h, k, il, ir]
      exact (e ((cmp_eq.mp k).trans (cmp_eq.mp h).symm)).elim

private theorem represent (f : V → Nat) (t : Tree) :
    ∃ r : Rank, ∀ v, t.Mem v → r.find v = some (f v) := by
  suffices ∀ a : Rank, ∃ b : Rank, ∀ v, t.Mem v ∨ a.find v = some (f v) →
      b.find v = some (f v) by
    obtain ⟨r, hr⟩ := this .leaf
    exact ⟨r, fun v m => hr v (.inl m)⟩
  induction t with
  | leaf => exact fun a => ⟨a, fun _ m => m.resolve_left (fun h => h.elim)⟩
  | node l x r il ir =>
    intro a
    obtain ⟨b, hb⟩ := il a
    obtain ⟨d, hd⟩ := ir b
    refine ⟨assign x (f x) d, fun v m => ?_⟩
    rw [find_assign]
    split
    · rename_i e
      rw [same_iff.mp e]
    · rename_i ne
      rcases m with (m | e | m) | m
      · exact hd _ (.inr (hb _ (.inl m)))
      · exact (ne (same_iff.mpr e)).elim
      · exact hd _ (.inl m)
      · exact hd _ (.inr (hb _ (.inr m)))

private theorem minimum (t : Tree) (v : V) :
    ∃ n : Nat, ((erase t).Mem v → ∃ u, t.Mem u ∧ state u = v ∧ height u = n) ∧
      ∀ u, t.Mem u → state u = v → n ≤ height u := by
  by_cases m : (erase t).Mem v
  · obtain ⟨u, hu, eq⟩ := mem_erase.mp m
    suffices ∀ n, ∀ w, t.Mem w → state w = v → height w = n →
        ∃ a : Nat, ((erase t).Mem v → ∃ u, t.Mem u ∧ state u = v ∧ height u = a) ∧
          ∀ u, t.Mem u → state u = v → a ≤ height u from this _ u hu eq rfl
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw ev e
      by_cases small : ∃ x, t.Mem x ∧ state x = v ∧ height x < n
      · obtain ⟨x, hx, xv, lt⟩ := small
        exact ih _ lt x hx xv rfl
      · exact ⟨n, fun _ => ⟨w, hw, ev, e⟩,
          fun x hx xv => Nat.le_of_not_lt fun lt => small ⟨x, hx, xv, lt⟩⟩
  · exact ⟨0, fun h => (m h).elim, fun _ _ _ => Nat.zero_le _⟩

theorem ranks (t : Tree) : ∃ r : Rank,
    (∀ v, (erase t).Mem v → ∃ u, t.Mem u ∧ state u = v ∧ height u = value r v) ∧
    ∀ u, t.Mem u → value r (state u) ≤ height u := by
  let f := fun v => Classical.choose (minimum t v)
  have spec := fun v => Classical.choose_spec (minimum t v)
  obtain ⟨r, hr⟩ := represent f (erase t)
  have eq (v) (m : (erase t).Mem v) : value r v = f v := by
    simp [value, hr _ m]
  refine ⟨r, fun v m => ?_, fun u m => ?_⟩
  · rw [eq v m]
    exact (spec v).1 m
  · rw [eq _ (mem_erase.mpr ⟨u, m, rfl⟩)]
    exact (spec _).2 u m rfl

end F0.V11.Replay.Graded
