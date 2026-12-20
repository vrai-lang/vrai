import TransitionCheck

namespace SourceSem.Chunks.Rust

variable {l : Layout} {xs us : List SpockIR.Val} {ys vs : List Val}

/-- Zip cannot drop an origin. Every recorded pair occurs in it,
    including the last, and every matched successor is a recorded pair. -/
theorem SameRows.pair {x y} (rows : SameRows l xs ys) (mem : x ∈ xs)
    (eq : project l x = some y) : (x,y) ∈ xs.zip ys := by
  induction rows with
  | nil => contradiction
  | cons head _ ih =>
    rcases List.mem_cons.mp mem with rfl | tail
    · cases Option.some.inj (eq.symm.trans head)
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih tail)

theorem SameRows.atIndex {x y} {i : Nat} (rows : SameRows l xs ys) (hx : xs[i]? = some x)
    (hy : ys[i]? = some y) : project l x = some y := by
  induction rows generalizing i with
  | nil => simp at hx
  | cons head _ ih =>
    cases i with
    | zero => simp at hx hy; subst_vars; exact head
    | succ i => exact ih hx hy

theorem matchOutputs_sound {key} (rows : SameRows l xs ys)
    (checked : matchOutputs key xs ys us vs = true) : SameRows l us vs ∧ us ⊆ xs := by
  induction us generalizing vs with
  | nil =>
    cases vs with
    | nil => exact ⟨.nil, List.nil_subset _⟩
    | cons => contradiction
  | cons u us ih =>
    cases vs with
    | nil => contradiction
    | cons v vs =>
      simp only [matchOutputs, Bool.and_eq_true, decide_eq_true_eq] at checked
      obtain ⟨⟨hx, hy⟩, tail⟩ := checked
      obtain ⟨paired, sub⟩ := ih tail
      exact ⟨.cons (rows.atIndex hx hy) paired, List.cons_subset.mpr ⟨List.mem_of_getElem? hx, sub⟩⟩

/-- Projection is one-to-one on this cover. This uses the source
    inventory's distinctness, never an assumption about all IR values. -/
theorem SameRows.inject {x u} (rows : SameRows l xs ys) (nd : ys.Nodup)
    (a : x ∈ xs) (b : u ∈ xs) (eq : project l x = project l u) : x = u := by
  induction rows with
  | nil => contradiction
  | cons head rest ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    rcases List.mem_cons.mp a with rfl | ha <;> rcases List.mem_cons.mp b with rfl | hb
    · rfl
    · obtain ⟨v, hv, ev⟩ := rest.member hb
      cases Option.some.inj (head.symm.trans (eq.trans ev))
      exact (fresh hv).elim
    · obtain ⟨v, hv, ev⟩ := rest.member ha
      cases Option.some.inj (head.symm.trans (eq.symm.trans ev))
      exact (fresh hv).elim
    · exact ih tail ha hb

/-- First occurrences of the IR candidate stream, using structural
    equality. The actual IR evaluator returns the unmodified stream. -/
def firstIR : List SpockIR.Val → List SpockIR.Val
  | [] => []
  | u :: tail => u :: (firstIR tail).filter (fun w => decide (w ≠ u))

theorem firstIR_mem {u} : u ∈ firstIR us ↔ u ∈ us := by
  induction us with
  | nil => simp [firstIR]
  | cons x xs ih =>
    by_cases e : u = x <;> simp [firstIR, ih, e]

private theorem filterPair {x y} (rows : SameRows l xs ys) (nd : ys.Nodup)
    (mem : x ∈ xs) (eq : project l x = some y)
    (pairs : SameRows l us vs) (sub : us ⊆ xs) :
    SameRows l (us.filter fun u => decide (u ≠ x)) (vs.filter fun v => decide (v ≠ y)) := by
  induction pairs with
  | nil => exact .nil
  | @cons u us v vs head _ ih =>
    obtain ⟨hu, tail⟩ := List.cons_subset.mp sub
    by_cases h : u = x
    · subst u
      cases Option.some.inj (head.symm.trans eq)
      simpa only [List.filter_cons, ne_eq, not_true_eq_false, decide_false,
        Bool.false_eq_true, ↓reduceIte] using ih tail
    · have ne : v ≠ y := fun e => h (rows.inject nd hu mem (by rw [head, eq, e]))
      simp only [List.filter_cons, decide_eq_true h, decide_eq_true ne, ↓reduceIte]
      exact .cons head (ih tail)

theorem SameRows.first (rows : SameRows l xs ys) (nd : ys.Nodup)
    (pairs : SameRows l us vs) (sub : us ⊆ xs) : SameRows l (firstIR us) (dedup vs) := by
  induction pairs with
  | nil => exact .nil
  | cons head _ ih =>
    obtain ⟨hu, tail⟩ := List.cons_subset.mp sub
    exact .cons head (filterPair rows nd hu head (ih tail)
      (fun _ hw => tail (firstIR_mem.mp hw)))

theorem SameRows.edge {x y} (rows : SameRows l xs ys) (nd : ys.Nodup)
    (mem : x ∈ xs) (eq : project l x = some y)
    (pairs : SameRows l us vs) (sub : us ⊆ xs) : x ∈ us ↔ y ∈ vs := by
  induction pairs with
  | nil => simp
  | @cons u us v vs head _ ih =>
    obtain ⟨hu, tail⟩ := List.cons_subset.mp sub
    have same : x = u ↔ y = v := by
      constructor
      · rintro rfl; exact Option.some.inj (eq.symm.trans head)
      · rintro rfl; exact rows.inject nd mem hu (eq.trans head.symm)
    rw [List.mem_cons, List.mem_cons, same, ih tail]

run_cmd audit ``matchOutputs_sound
run_cmd audit ``SameRows.first
run_cmd audit ``SameRows.edge
end SourceSem.Chunks.Rust
