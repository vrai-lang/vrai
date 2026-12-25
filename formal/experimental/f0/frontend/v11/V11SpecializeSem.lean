import V11SpecializeRead

/-!
# What the generated sequence code computes

`specialize` writes `map`, `all` and `fold` as one comprehension, one quantifier and one function that calls itself.
Here are the core terms that the elaborator gives for them, and proofs about those terms, for every program, sequence and
callback:

- `map_core`: the results of the callback, in the order of the sequence;
- `all_core`: the callback from the left, and nothing after the first `false`;
- `fold_core`: the callback from the left, each time on what the one before gave.

A callback may fault, and then so does the whole. That a program has these terms is a separate check for each
program, by `bodyAt` in the kernel. No verdict rests on this file.
-/

namespace F0.V11.Specialize
open SourceSem (Res Gap)

/-! ## The meaning -/

/-- The callback on every element, in order. -/
def maps (g : V → Res V) : List V → Res (List V)
  | [] => .ok []
  | x :: xs => (g x).bind fun y => (maps g xs).bind fun ys => .ok (y :: ys)

/-- The callback from the left. -/
def folds (g : V → V → Res V) (a : V) : List V → Res V
  | [] => .ok a
  | x :: xs => (g a x).bind fun a => folds g a xs

/-- Without faults these are the functions of the library. -/
theorem maps_ok {g : V → Res V} {h : V → V} : ∀ {xs}, (∀ x ∈ xs, g x = .ok (h x)) → maps g xs = .ok (xs.map h)
  | [], _ => rfl
  | x :: xs, ok => by
    simp only [maps, ok x List.mem_cons_self, maps_ok fun y m => ok y (List.mem_cons_of_mem _ m), Res.bind,
      List.map_cons]

theorem folds_ok {g : V → V → Res V} {h : V → V → V} : ∀ {xs a}, (∀ a, ∀ x ∈ xs, g a x = .ok (h a x)) →
    folds g a xs = .ok (xs.foldl h a)
  | [], _, _ => rfl
  | x :: xs, a, ok => by
    simp only [folds, ok a x List.mem_cons_self, Res.bind, List.foldl_cons]
    exact folds_ok fun a y m => ok a y (List.mem_cons_of_mem _ m)

/-! ## The terms -/

/-- `[apply?k(f?, x?) for x? in xs?]`, with `f?` and `xs?` as the last two locals. -/
def mapCore (k : Nat) : Core := .collect (.var 1) (.list [.call k [.var 1, .var 0]])

/-- `all i? in 0..xs?.len() { apply?k(f?, xs?[i?]) }` -/
def allCore (k : Nat) : Core :=
  .all (.op (.range false) [.lit (.int 0), .op .len [.var 1]]) (.call k [.var 1, .op .at [.var 2, .var 0]])

/-- The body of `fold?h(xs?, i?, n?, acc?, f?)`. -/
def foldCore (h k : Nat) : Core :=
  .ite (.op (.rel .ge) [.var 3, .var 2]) (.var 1)
    (.call h [.var 4, .op (.arith .add true 64) [.var 3, .lit (.int 1)], .var 2,
      .call k [.var 0, .var 1, .op .at [.var 4, .var 3]], .var 0])

/-! ## The proofs -/

theorem eval_succ (p : Prog) (n env e) : eval p (n + 1) env e = evalStep p (interp p n) env e := rfl
theorem interp_ev (p : Prog) (n) : (interp p n).ev = eval p n := rfl

theorem nth_get {α} : ∀ (xs : List α) i, nth xs i = xs[i]?
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: xs, i + 1 => nth_get xs i

theorem gather_maps {g f : V → Res V} : ∀ {xs}, (∀ x ∈ xs, f x = (g x).bind fun y => .ok (.list [y])) →
    gather f xs = maps g xs
  | [], _ => rfl
  | x :: xs, same => by
    simp only [gather, maps, same x List.mem_cons_self,
      gather_maps fun y m => same y (List.mem_cons_of_mem _ m)]
    cases g x <;> simp only [Res.bind]
    cases maps g xs <;> rfl

/-- `map`: every result, in order. -/
theorem map_core {p : Prog} {k b c xs env M} {g : V → Res V} (body : nth p.funcs k = some b)
    (step : ∀ m, M ≤ m → ∀ x ∈ xs, eval p m [x, c] b = g x) {m} (fuel : M + 4 ≤ m) :
    eval p m (c :: .list xs :: env) (mapCore k) = (maps g xs).bind fun ys => .ok (.list ys) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' fuel
  have n4 : n + (M + 4) = (n + M) + 1 + 1 + 1 + 1 := by omega
  rw [n4, mapCore, eval_succ]
  simp only [evalStep, evCollect, interp_ev]
  rw [show eval p (n + M + 1 + 1 + 1) (c :: .list xs :: env) (.var 1) = .ok (.list xs) from rfl]
  simp only [elements, Res.bind]
  have same : ∀ x ∈ xs, eval p (n + M + 1 + 1 + 1) (x :: c :: .list xs :: env)
      (.list [.call k [.var 1, .var 0]]) = (g x).bind fun y => .ok (.list [y]) := by
    intro x m
    rw [eval_succ]
    simp only [evalStep, evals, interp_ev]
    rw [eval_succ]
    simp only [evalStep, evCall, evals, interp_ev, body]
    rw [show eval p (n + M + 1) (x :: c :: .list xs :: env) (.var 1) = .ok c from rfl,
      show eval p (n + M + 1) (x :: c :: .list xs :: env) (.var 0) = .ok x from rfl]
    simp only [Res.bind, frame, step (n + M + 1) (by omega) x m]
    cases g x <;> rfl
  rw [gather_maps same]

theorem isNeg_nat (i : Nat) : isNeg (Int.ofNat i) = false := by
  cases i <;> rfl

theorem quant_places {g f : V → Res V} {xs : List V} :
    ∀ (rest : List V) (i : Nat), xs.drop i = rest →
      (∀ j x, xs[j]? = some x → f (.int (Int.ofNat j)) = g x) →
      quant true f ((List.range' i rest.length).map fun j => .int (Int.ofNat j)) = quant true g rest
  | [], _, _, _ => rfl
  | x :: rest, i, at_, same => by
    have here : xs[i]? = some x := by
      have := congrArg (·[0]?) at_
      simpa using this
    have next : xs.drop (i + 1) = rest := by
      have := congrArg (List.drop 1) at_
      simpa [List.drop_drop, Nat.add_comm] using this
    simp only [List.length_cons, List.range'_succ, List.map_cons, quant, same i x here,
      quant_places rest (i + 1) next same]

/-- `all`: `quant true` on the elements themselves. It goes from the left and ends at the first `false`. The bound is
the one on built sets. A longer sequence is a gap, so it has no verdict. -/
theorem all_core {p : Prog} {k b c xs env M} {g : V → Res V} (body : nth p.funcs k = some b)
    (few : xs.length ≤ budgetSet) (step : ∀ m, M ≤ m → ∀ x ∈ xs, eval p m [x, c] b = g x) {m}
    (fuel : M + 5 ≤ m) : eval p m (c :: .list xs :: env) (allCore k) = quant true g xs := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' fuel
  have n5 : n + (M + 5) = (n + M) + 1 + 1 + 1 + 1 + 1 := by omega
  rw [n5, allCore, eval_succ]
  simp only [evalStep, interp_ev]
  have places : eval p (n + M + 1 + 1 + 1 + 1) (c :: .list xs :: env)
      (.op (.range false) [.lit (.int 0), .op .len [.var 1]]) =
        .ok (.list ((List.range' 0 xs.length).map fun j => .int (Int.ofNat j))) := by
    change rangeSet 0 (Int.ofNat xs.length) false = _
    have len : ((Int.ofNat xs.length : Int) - 0).toNat = xs.length := by simp
    simp only [rangeSet, Bool.false_eq_true, ite_false, len, Nat.ble_eq.mpr few, ite_true,
      List.range_eq_range', Int.zero_add]
  rw [places]
  simp only [elements, Res.bind]
  refine quant_places xs 0 rfl fun j x at_ => ?_
  rw [eval_succ]
  simp only [evalStep, evCall, evals, interp_ev, body]
  have elem : eval p (n + M + 1 + 1 + 1) (.int (Int.ofNat j) :: c :: .list xs :: env)
      (.op .at [.var 2, .var 0]) = .ok x := by
    change (if isNeg (Int.ofNat j) then Res.fault else orFault (nth xs (Int.ofNat j).toNat)) = _
    rw [isNeg_nat, nth_get, show (Int.ofNat j).toNat = j from rfl, at_]
    rfl
  rw [elem, show eval p (n + M + 1 + 1 + 1) (.int (Int.ofNat j) :: c :: .list xs :: env) (.var 1) = .ok c from rfl]
  simp only [Res.bind, frame]
  exact step _ (by omega) x (List.mem_of_getElem? at_)

theorem ile_iff {a b : Int} : ile a b = true ↔ a ≤ b := by
  have swap := icmp_swap b a
  unfold ile
  rw [← Int.not_lt, ← icmp_lt, ← swap]
  cases icmp b a <;> simp [Ordering.swap]

/-- `fold`, from any place of the sequence. -/
theorem fold_from {p : Prog} {h k b c xs M} {g : V → V → Res V} (self : nth p.funcs h = some (foldCore h k))
    (body : nth p.funcs k = some b) (few : xs.length < 2 ^ 63)
    (step : ∀ m, M ≤ m → ∀ a, ∀ x ∈ xs, eval p m [x, a, c] b = g a x) :
    ∀ (rest : List V) (i : Nat) (a : V) (m : Nat), xs.drop i = rest → i + rest.length = xs.length →
      M + 2 * rest.length + 6 ≤ m →
      eval p m [c, a, .int (Int.ofNat xs.length), .int (Int.ofNat i), .list xs] (foldCore h k) = folds g a rest := by
  intro rest
  induction rest with
  | nil =>
    intro i a m _ len fuel
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 + 1 := ⟨m - 3, by simp only [List.length_nil] at fuel; omega⟩
    simp only [List.length_nil, Nat.add_zero] at len
    rw [eval_succ, foldCore]
    simp only [evalStep, interp_ev]
    have done : eval p (n + 1 + 1) [c, a, .int (Int.ofNat xs.length), .int (Int.ofNat i), .list xs]
        (.op (.rel .ge) [.var 3, .var 2]) = .ok (.bool (ile (Int.ofNat xs.length) (Int.ofNat i))) := rfl
    rw [done, ile_iff.mpr (by rw [len]; exact Int.le_refl _)]
    rfl
  | cons x rest ih =>
    intro i a m at_ len fuel
    simp only [List.length_cons] at len fuel
    obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 + 1 + 1 + 1 + 1 := ⟨m - 5, by omega⟩
    have here : xs[i]? = some x := by
      have := congrArg (·[0]?) at_
      simpa using this
    have next : xs.drop (i + 1) = rest := by
      have := congrArg (List.drop 1) at_
      simpa [List.drop_drop, Nat.add_comm] using this
    rw [eval_succ, foldCore]
    simp only [evalStep, interp_ev]
    have more : eval p (n + 1 + 1 + 1 + 1) [c, a, .int (Int.ofNat xs.length), .int (Int.ofNat i), .list xs]
        (.op (.rel .ge) [.var 3, .var 2]) = .ok (.bool (ile (Int.ofNat xs.length) (Int.ofNat i))) := rfl
    have not_ : ile (Int.ofNat xs.length) (Int.ofNat i) = false := by
      rw [← Bool.not_eq_true, ile_iff, Int.not_le]
      exact Int.ofNat_lt.mpr (by omega)
    rw [more, not_]
    simp only [onBool]
    rw [eval_succ]
    simp only [evalStep, evCall, evals, interp_ev, self]
    generalize env_ : [c, a, V.int (Int.ofNat xs.length), V.int (Int.ofNat i), V.list xs] = env
    have v4 : eval p (n + 1 + 1 + 1) env (.var 4) = .ok (.list xs) := by subst env_; rfl
    have v2 : eval p (n + 1 + 1 + 1) env (.var 2) = .ok (.int (Int.ofNat xs.length)) := by subst env_; rfl
    have v0 : eval p (n + 1 + 1 + 1) env (.var 0) = .ok c := by subst env_; rfl
    have up : eval p (n + 1 + 1 + 1) env (.op (.arith .add true 64) [.var 3, .lit (.int 1)]) =
        .ok (.int (Int.ofNat (i + 1))) := by
      subst env_
      change fit true 64 (Int.ofNat i + 1) = _
      have low : ile (lowest true 64) (Int.ofNat i + 1) = true := by
        rw [ile_iff]
        exact Int.le_trans (by decide) (Int.natCast_nonneg (i + 1))
      have high : ile (Int.ofNat i + 1) (highest true 64) = true := by
        rw [ile_iff]
        change Int.ofNat (i + 1) ≤ Int.ofNat _
        refine Int.ofNat_le.mpr ?_
        simp only [ite_true]
        omega
      simp only [fit, low, high, Bool.and_self, ite_true]
      rfl
    have one : eval p (n + 1 + 1 + 1) env (.call k [.var 0, .var 1, .op .at [.var 4, .var 3]]) = g a x := by
      subst env_
      rw [eval_succ]
      simp only [evalStep, evCall, evals, interp_ev, body]
      have elem : eval p (n + 1 + 1) [c, a, .int (Int.ofNat xs.length), .int (Int.ofNat i), .list xs]
          (.op .at [.var 4, .var 3]) = .ok x := by
        change (if isNeg (Int.ofNat i) then Res.fault else orFault (nth xs (Int.ofNat i).toNat)) = _
        rw [isNeg_nat, nth_get, show (Int.ofNat i).toNat = i from rfl, here]
        rfl
      rw [elem]
      exact step (n + 1 + 1) (by omega) a x (List.mem_of_getElem? here)
    rw [v4, up, v2, one, v0]
    simp only [folds]
    cases g a x with
    | ok y =>
      simp only [Res.bind, frame]
      exact ih (i + 1) y (n + 1 + 1 + 1) next (by omega) (by omega)
    | fault => rfl
    | gap => rfl

/-- `fold`: the call that `specialize` writes gives the fold from the left, for a callback that takes what it has
first and the element second. The bound on the length is that of `Int`. -/
theorem fold_core {p : Prog} {h k b c xs M} {g : V → V → Res V} (self : nth p.funcs h = some (foldCore h k))
    (body : nth p.funcs k = some b) (few : xs.length < 2 ^ 63)
    (step : ∀ m, M ≤ m → ∀ a, ∀ x ∈ xs, eval p m [x, a, c] b = g a x) (a : V) {m}
    (fuel : M + 2 * xs.length + 6 ≤ m) :
    eval p m [c, a, .int (Int.ofNat xs.length), .int 0, .list xs] (foldCore h k) = folds g a xs :=
  fold_from self body few step xs 0 a m rfl (by simp) fuel

end F0.V11.Specialize