import V11AssumeCert

/-!
# Quantifiers over ranges and comprehensions over tables, without the set

`evalU` says what a range and `maps` mean, however many elements they have. The rules here prove what is done with
the elements, from the source, and never build the set:

- **Ranges.** `evalU_all_range` turns `all x in a..=z { b }` into its values in order. `affineTrue` evaluates `b` once for
  all of them, with every number that depends on `x` as `m * x + k`. It checks overflow at both ends and gives up
  where the answer could depend on `x`. `all_range` then proves the quantifier. `all_range_fails` and
  `all_range_faults` prove that it stops at a certain `x`, after the values before that are true.
- **Tables.** `evalU_collect_maps` turns a comprehension over `maps(ks, vs)` into `sift`, which fills one key at a time and
  evaluates the body at one table at a time. It is the same as `gather` over all tables, faults and gaps
  included (`sift_gather`). `sift_cons` and `sift_fault` prove it in pieces, one value of a key each.

The rules are equations or follow from equations, so a fault stays a fault, at the first place that has one. No
statement depends on this file.
-/

namespace F0.V11
open Surface (Graph)
open SourceSem (Res Gap Pred Verdict)

/-! ## The elements of a range -/

theorem rangeAll_open {a z} : rangeAll a z false = rangeAll a (z - 1) true := by
  simp only [rangeAll, ite_true, Bool.false_eq_true, ite_false, Int.sub_add_cancel]

/-- The last number of a range. -/
def lastOf (z : Int) (inclusive : Bool) : Int := if inclusive then z else z - 1

theorem rangeAll_last {a z inc} : rangeAll a z inc = rangeAll a (lastOf z inc) true := by
  cases inc
  · exact rangeAll_open
  · rfl

theorem rangeAll_cut {a k z : Int} (l : a ≤ k) (h : k ≤ z) :
    rangeAll a z true = rangeAll a (k - 1) true ++ .int k :: rangeAll (k + 1) z true := by
  have size : (z + 1 - a).toNat = (k - a).toNat + (1 + (z - k).toNat) := by omega
  simp only [rangeAll, ite_true, size, List.range_add, List.map_append, List.map_map, Int.sub_add_cancel]
  have tail : (z + 1 - (k + 1)).toNat = (z - k).toNat := by omega
  rw [tail]
  congr 1
  simp only [List.range_one, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, Function.comp_def, Int.ofNat_eq_natCast]
  congr 1
  · congr 1
    omega
  · apply List.map_congr_left
    intro i _
    congr 1
    omega

theorem quant_all_true {f : V → Res V} : ∀ {vs}, (∀ v ∈ vs, f v = .ok (.bool true)) →
    quant true f vs = .ok (.bool true)
  | [], _ => rfl
  | v :: vs, h => by
    simp only [quant, h v List.mem_cons_self]
    exact quant_all_true fun w hw => h w (List.mem_cons_of_mem _ hw)

/-- `all` over a range, whatever it comes to: its values, in order. The domain is not evaluated as a set. -/
theorem evalU_all_range {p n env inc lo hi b a z} (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) : evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) =
      quant true (fun v => evalU p (n + 1) (v :: env) b) (rangeAll a (lastOf z inc) true) := by
  have dom : evalU p (n + 1) env (.op (.range inc) [lo, hi]) = .ok (.list (rangeAll a z inc)) := by
    change (evals (evalU p n env) [lo, hi]).bind _ = _
    simp only [evals, l, h]
    rfl
  change (elements (evalU p (n + 1) env _)).bind _ = _
  rw [dom, rangeAll_last]
  rfl

/-! ## One evaluation for every number of a range -/

/-- A value that may depend on the number `x`. -/
inductive Affine where
  | val (v : V)
  /-- The number `m * x + k`. -/
  | line (m k : Int)

namespace Affine

def at_ (x : Int) : Affine → V
  | val v => v
  | line m k => .int (m * x + k)

def number : Affine → Option (Int × Int)
  | val (.int k) => some (0, k)
  | line m k => some (m, k)
  | _ => none

def values : List Affine → Option (List V)
  | [] => some []
  | val v :: ss => (values ss).map (v :: ·)
  | line .. :: _ => none

/-- Is `m * x + k` from `l` to `h` for every `x` from `a` to `z`? It is if it is so at both ends. -/
def between (a z m k l h : Int) : Bool :=
  (ile l (m * a + k) && ile (m * a + k) h) && (ile l (m * z + k) && ile (m * z + k) h)

/-- `m * x + k`, if it never overflows. -/
def fits (a z : Int) (s : Bool) (w : Nat) (m k : Int) : Option Affine :=
  if between a z m k (lowest s w) (highest s w) then some (line m k) else none

/-- Is `m * x + k` negative for every `x`, or for none? -/
def negative (a z m k : Int) : Option Bool :=
  if ilt (m * a + k) 0 && ilt (m * z + k) 0 then some true
  else if ile 0 (m * a + k) && ile 0 (m * z + k) then some false else none

def truth (b : Option Bool) : Option Affine := b.map fun b => val (.bool b)

/-- Are the two numbers equal for every `x`, or for none? `m` and `k` are those of the difference. -/
def zero (a z m k : Int) : Option Bool :=
  if isZero m && isZero k then some true
  else match negative a z m k, negative a z (-m) (-k) with
    | some true, _ | _, some true => some false
    | _, _ => none

/-- The operators on two numbers of which one depends on `x`. A remainder needs a number that is never negative, and a
positive divisor that divides `m`. -/
def binary (a z : Int) : Op → Int × Int → Int × Int → Option Affine
  | .arith .add s w, (m, k), (m', k') => fits a z s w (m + m') (k + k')
  | .arith .sub s w, (m, k), (m', k') => fits a z s w (m - m') (k - k')
  | .arith .mul s w, (m, k), (m', k') =>
    if isZero m then fits a z s w (k * m') (k * k')
    else if isZero m' then fits a z s w (m * k') (k * k') else none
  | .arith .intRem s w, (m, k), (m', d) =>
    if isZero m' && ilt 0 d && isZero (m % d) && between a z m k 0 (highest s w) then some (val (.int (k % d)))
    else none
  | .rel .lt, (m, k), (m', k') => truth (negative a z (m - m') (k - k'))
  | .rel .ge, (m, k), (m', k') => truth ((negative a z (m - m') (k - k')).map (!·))
  | .rel .gt, (m, k), (m', k') => truth (negative a z (m' - m) (k' - k))
  | .rel .le, (m, k), (m', k') => truth ((negative a z (m' - m) (k' - k)).map (!·))
  | .eq, (m, k), (m', k') => truth (zero a z (m - m') (k - k'))
  | .ne, (m, k), (m', k') => truth ((zero a z (m - m') (k - k')).map (!·))
  | _, _, _ => none

def operate (a z : Int) (o : Op) (ss : List Affine) : Option Affine :=
  match values ss with
  | some vs => match applyU o vs with
    | .ok v => some (val v)
    | _ => none
  | none => match ss with
    | [s, t] => match number s, number t with
      | some x, some y => binary a z o x y
      | _, _ => none
    | _ => none

def each (f : Core → Option Affine) : List Core → Option (List Affine)
  | [] => some []
  | e :: es => match f e, each f es with
    | some s, some ss => some (s :: ss)
    | _, _ => none

def framed : List Affine → List Affine → List Affine
  | [], env => env
  | s :: ss, env => framed ss (s :: env)

end Affine

/-- Evaluate `e` once for every `x` from `a` to `z`. `none` says nothing: there may be a fault, or an answer that
depends on `x`, or a form that is not read here. -/
def affine (p : Prog) (a z : Int) : Nat → List Affine → Core → Option Affine
  | 0, _, _ => none
  | n + 1, env, e => match e with
    | .lit v => some (.val v)
    | .var i => nth env i
    | .op o es => (Affine.each (affine p a z n env) es).bind (Affine.operate a z o)
    | .ite c t e => match affine p a z n env c with
      | some (.val (.bool true)) => affine p a z n env t
      | some (.val (.bool false)) => affine p a z n env e
      | _ => none
    | .let_ d b => (affine p a z n env d).bind fun s => affine p a z n (s :: env) b
    | .call f es => (Affine.each (affine p a z n env) es).bind fun ss =>
      (nth p.funcs f).bind (affine p a z n (Affine.framed ss []))
    | _ => none

private theorem ile_true {a b : Int} : ile a b = true ↔ a ≤ b := by
  unfold ile
  cases h : icmp a b
  · simp [Int.le_of_lt (icmp_lt.mp h)]
  · simp [icmp_eq.mp h]
  · have : ¬ a < b := fun k => by rw [icmp_lt.mpr k] at h; cases h
    have : a ≠ b := fun k => by rw [icmp_eq.mpr k] at h; cases h
    simp
    omega

private theorem ilt_true {a b : Int} : ilt a b = true ↔ a < b := by
  unfold ilt
  rw [← icmp_lt]
  cases icmp a b <;> simp

private theorem isZero_true {a : Int} : isZero a = true ↔ a = 0 := by
  unfold isZero
  rw [← icmp_eq]
  cases icmp a 0 <;> simp

private theorem fit_ok {s w y} (l : lowest s w ≤ y) (h : y ≤ highest s w) : fit s w y = .ok (.int y) := by
  simp [fit, ile_true.mpr l, ile_true.mpr h]

private theorem nth_mapped {α β} {f : α → β} : ∀ {xs : List α} {i y}, nth xs i = some y → nth (xs.map f) i = some (f y)
  | [], _, _, h => by cases h
  | _ :: _, 0, _, h => by cases h; rfl
  | _ :: xs, i + 1, _, h => nth_mapped (xs := xs) h

namespace Affine

/-- A line takes its least and its greatest value at the ends. -/
theorem ends {a z m k l h x : Int} (p : a ≤ x) (q : x ≤ z) (la : l ≤ m * a + k) (ah : m * a + k ≤ h)
    (lz : l ≤ m * z + k) (zh : m * z + k ≤ h) : l ≤ m * x + k ∧ m * x + k ≤ h := by
  rcases Int.le_total 0 m with s | s
  · have := Int.mul_le_mul_of_nonneg_left p s
    have := Int.mul_le_mul_of_nonneg_left q s
    omega
  · have := Int.mul_le_mul_of_nonpos_left s p
    have := Int.mul_le_mul_of_nonpos_left s q
    omega

theorem between_sound {a z m k l h x} (p : a ≤ x) (q : x ≤ z) (t : between a z m k l h = true) :
    l ≤ m * x + k ∧ m * x + k ≤ h := by
  simp only [between, Bool.and_eq_true, ile_true] at t
  exact ends p q t.1.1 t.1.2 t.2.1 t.2.2

theorem fits_sound {a z s w m k x r} (p : a ≤ x) (q : x ≤ z) (t : fits a z s w m k = some r) :
    fit s w (m * x + k) = .ok (r.at_ x) := by
  unfold fits at t
  split at t
  · rename_i t'
    cases t
    have := between_sound p q t'
    exact fit_ok this.1 this.2
  · cases t

theorem negative_sound {a z m k x b} (p : a ≤ x) (q : x ≤ z) (t : negative a z m k = some b) :
    b = decide (m * x + k < 0) := by
  unfold negative at t
  split at t
  · rename_i t'
    cases t
    simp only [Bool.and_eq_true, ilt_true] at t'
    rcases Int.le_total 0 m with s | s
    · have := Int.mul_le_mul_of_nonneg_left q s
      exact (decide_eq_true (by omega)).symm
    · have := Int.mul_le_mul_of_nonpos_left s p
      exact (decide_eq_true (by omega)).symm
  · split at t
    · rename_i t'
      cases t
      simp only [Bool.and_eq_true, ile_true] at t'
      rcases Int.le_total 0 m with s | s
      · have := Int.mul_le_mul_of_nonneg_left p s
        exact (decide_eq_false (by omega)).symm
      · have := Int.mul_le_mul_of_nonpos_left s q
        exact (decide_eq_false (by omega)).symm
    · cases t

theorem zero_sound {a z m k x b} (p : a ≤ x) (q : x ≤ z) (t : zero a z m k = some b) :
    b = decide (m * x + k = 0) := by
  unfold zero at t
  split at t
  · rename_i t'
    cases t
    simp only [Bool.and_eq_true, isZero_true] at t'
    simp [t'.1, t'.2]
  · split at t
    · rename_i t'
      cases t
      have := of_decide_eq_true (negative_sound p q t').symm
      exact (decide_eq_false (by omega)).symm
    · rename_i t' _
      cases t
      have := of_decide_eq_true (negative_sound p q t').symm
      rw [Int.neg_mul] at this
      exact (decide_eq_false (by omega)).symm
    · cases t

theorem number_sound {s : Affine} {m k x} (t : s.number = some (m, k)) : s.at_ x = .int (m * x + k) := by
  unfold number at t
  split at t
  · cases t; simp [at_]
  · cases t; rfl
  · cases t

theorem values_sound {x} : ∀ {ss vs}, values ss = some vs → ss.map (at_ x) = vs
  | [], _, h => by cases h; rfl
  | val v :: ss, _, h => by
    simp only [values, Option.map_eq_some_iff] at h
    obtain ⟨vs, h, rfl⟩ := h
    simp [at_, values_sound h]
  | line .. :: _, _, h => by cases h

private theorem same_int {a b : Int} : (V.int a).same (.int b) = decide (a = b) := by
  by_cases h : a = b
  · rw [h, same_iff.mpr rfl]; simp
  · have : (V.int a).same (.int b) ≠ true := fun k => h (V.int.inj (same_iff.mp k))
    simp [h, this]

theorem binary_sound {a z o m k m' k' x r} (p : a ≤ x) (q : x ≤ z) (t : binary a z o (m, k) (m', k') = some r) :
    applyU o [.int (m * x + k), .int (m' * x + k')] = .ok (r.at_ x) := by
  have add : m * x + k + (m' * x + k') = (m + m') * x + (k + k') := by rw [Int.add_mul]; omega
  have sub : (m - m') * x + (k - k') = m * x + k - (m' * x + k') := by rw [Int.sub_mul]; omega
  have sub' : (m' - m) * x + (k' - k) = m' * x + k' - (m * x + k) := by rw [Int.sub_mul]; omega
  unfold binary at t
  split at t <;> try contradiction
  all_goals
    rename_i one two
    cases one
    cases two
  · change fit _ _ (_ + _) = _
    rw [add]
    exact fits_sound p q t
  · change fit _ _ (_ - _) = _
    rw [← sub]
    exact fits_sound p q t
  · change fit _ _ (_ * _) = _
    split at t
    · rename_i m0
      have : (m * x + k) * (m' * x + k') = k * m' * x + k * k' := by
        rw [isZero_true.mp m0, Int.zero_mul, Int.zero_add, Int.mul_add, Int.mul_assoc]
      rw [this]
      exact fits_sound p q t
    · split at t
      · rename_i m0
        have : (m * x + k) * (m' * x + k') = m * k' * x + k * k' := by
          rw [isZero_true.mp m0, Int.zero_mul, Int.zero_add, Int.add_mul, Int.mul_right_comm]
        rw [this]
        exact fits_sound p q t
      · cases t
  · split at t
    · rename_i t'
      cases t
      simp only [Bool.and_eq_true, isZero_true, ilt_true] at t'
      obtain ⟨⟨⟨m0, pos⟩, divides⟩, inside⟩ := t'
      have range := between_sound p q inside
      have step : (m * x + k).tmod k' = k % k' := by
        rw [Int.tmod_eq_emod_of_nonneg range.1, Int.add_emod, Int.mul_emod, divides]
        simp
      have low := Int.emod_nonneg k (Int.ne_of_gt pos)
      have high : k % k' ≤ m * x + k := by
        rw [← step, Int.tmod_eq_emod_of_nonneg range.1]
        have whole := Int.mul_ediv_add_emod (m * x + k) k'
        have := Int.mul_nonneg (Int.le_of_lt pos) (Int.ediv_nonneg range.1 (Int.le_of_lt pos))
        omega
      have least : ∀ {s w}, lowest s w ≤ 0 := by
        intro s w
        unfold lowest
        split
        · exact Int.neg_nonpos_of_nonneg (Int.natCast_nonneg _)
        · exact Int.le_refl _
      subst m0
      change (if isZero (0 * x + k') then Res.fault else fit _ _ (Int.tmod _ (0 * x + k'))) = _
      rw [Int.zero_mul, Int.zero_add, step]
      have : isZero k' = false := by
        cases e : isZero k'
        · rfl
        · have := isZero_true.mp e; omega
      rw [this]
      exact fit_ok (Int.le_trans least low) (Int.le_trans high range.2)
    · cases t
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨b, t, rfl⟩ := t
    change Res.ok (V.bool (ilt _ _)) = _
    have := negative_sound p q t
    rw [sub] at this
    simp only [at_, this, Res.ok.injEq, V.bool.injEq]
    rw [Bool.eq_iff_iff, ilt_true, decide_eq_true_iff]
    omega
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨_, ⟨b, t, rfl⟩, rfl⟩ := t
    change Res.ok (V.bool (ile _ _)) = _
    have := negative_sound p q t
    rw [sub] at this
    simp only [at_, this, Res.ok.injEq, V.bool.injEq]
    rw [Bool.eq_iff_iff, ile_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨b, t, rfl⟩ := t
    change Res.ok (V.bool (ilt _ _)) = _
    have := negative_sound p q t
    rw [sub'] at this
    simp only [at_, this, Res.ok.injEq, V.bool.injEq]
    rw [Bool.eq_iff_iff, ilt_true, decide_eq_true_iff]
    omega
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨_, ⟨b, t, rfl⟩, rfl⟩ := t
    change Res.ok (V.bool (ile _ _)) = _
    have := negative_sound p q t
    rw [sub'] at this
    simp only [at_, this, Res.ok.injEq, V.bool.injEq]
    rw [Bool.eq_iff_iff, ile_true, Bool.not_eq_true', decide_eq_false_iff_not]
    omega
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨b, t, rfl⟩ := t
    change Res.ok (V.bool (V.same _ _)) = _
    have := zero_sound p q t
    rw [sub] at this
    simp only [at_, this, same_int, Res.ok.injEq, V.bool.injEq, decide_eq_decide]
    omega
  · simp only [truth, Option.map_eq_some_iff] at t
    obtain ⟨_, ⟨b, t, rfl⟩, rfl⟩ := t
    change Res.ok (V.bool (!V.same _ _)) = _
    have := zero_sound p q t
    rw [sub] at this
    simp only [at_, this, same_int, Res.ok.injEq, V.bool.injEq]
    congr 1
    rw [decide_eq_decide]
    omega

theorem operate_sound {a z o ss x r} (p : a ≤ x) (q : x ≤ z) (t : operate a z o ss = some r) :
    applyU o (ss.map (at_ x)) = .ok (r.at_ x) := by
  unfold operate at t
  split at t
  · rename_i vs known
    rw [values_sound known]
    split at t
    · rename_i v e
      cases t
      exact e
    · cases t
  · split at t
    · split at t
      · rename_i one two
        simp only [List.map_cons, List.map_nil, number_sound one, number_sound two]
        exact binary_sound p q t
      · cases t
    · cases t

theorem each_sound {f : Core → Option Affine} {g : Core → Res V} {x} (h : ∀ e s, f e = some s → g e = .ok (s.at_ x)) :
    ∀ {es ss}, each f es = some ss → evals g es = .ok (ss.map (at_ x))
  | [], _, t => by cases t; rfl
  | e :: es, _, t => by
    unfold each at t
    split at t
    · rename_i s ss one rest
      cases t
      simp only [evals, h e s one, each_sound h rest, List.map_cons]
    · cases t

theorem framed_at {x} : ∀ {ss env : List Affine}, (framed ss env).map (at_ x) = frame (ss.map (at_ x)) (env.map (at_ x))
  | [], _ => rfl
  | s :: ss, env => by
    simp only [framed, List.map_cons, frame]
    exact framed_at (ss := ss) (env := s :: env)

end Affine

open Affine in
/-- **What is evaluated once holds of every number of the range.** -/
theorem affine_sound {p a z x} (l : a ≤ x) (h : x ≤ z) : ∀ {n env e s}, affine p a z n env e = some s →
    evalU p n (env.map (at_ x)) e = .ok (s.at_ x)
  | 0, _, _, _, t => by cases t
  | n + 1, env, e, s, t => by
    unfold affine at t
    split at t
    · cases t; rfl
    · change evLocal _ _ = _
      unfold evLocal
      rw [nth_mapped t]
    · simp only [Option.bind_eq_some_iff] at t
      obtain ⟨ss, args, t⟩ := t
      change (evals (evalU p n _) _).bind _ = _
      rw [each_sound (fun e s k => affine_sound l h k) args]
      exact operate_sound l h t
    · change onBool (evalU p n _ _) (fun _ => evalU p n _ _) (fun _ => evalU p n _ _) .fault .gap = _
      split at t
      · rename_i c
        rw [affine_sound l h c]
        exact affine_sound l h t
      · rename_i c
        rw [affine_sound l h c]
        exact affine_sound l h t
      · cases t
    · simp only [Option.bind_eq_some_iff] at t
      obtain ⟨d, one, t⟩ := t
      change (evalU p n _ _).bind _ = _
      rw [affine_sound l h one]
      exact affine_sound (env := d :: env) l h t
    · simp only [Option.bind_eq_some_iff] at t
      obtain ⟨ss, args, b, body, t⟩ := t
      change (evals (evalU p n _) _).bind _ = _
      rw [each_sound (fun e s k => affine_sound l h k) args]
      simp only [Res.bind, body]
      have := affine_sound l h t
      rw [framed_at] at this
      exact this
    · cases t

/-- Is `b` true for every `x` from `a` to `z`, bound as the newest local? The kernel evaluates `b` once. -/
def affineTrue (p : Prog) (a z : Int) (n : Nat) (env : List V) (b : Core) : Bool :=
  ilt z a || match affine p a z n (.line 1 0 :: env.map .val) b with
    | some (.val (.bool true)) => true
    | _ => false

theorem affineTrue_sound {p a z n env b} (t : affineTrue p a z n env b = true) {x} (l : a ≤ x) (h : x ≤ z) :
    evalU p n (.int x :: env) b = .ok (.bool true) := by
  simp only [affineTrue, Bool.or_eq_true, ilt_true] at t
  rcases t with t | t
  · omega
  · split at t
    · rename_i e
      have := affine_sound l h e
      simpa [Affine.at_, Function.comp_def] using this
    · cases t

theorem quant_affine {p a z n env b} (t : affineTrue p a z n env b = true) :
    quant true (fun v => evalU p n (v :: env) b) (rangeAll a z true) = .ok (.bool true) :=
  quant_all_true fun v hv => by
    obtain ⟨x, l, h, rfl⟩ := mem_rangeAll.mp hv
    exact affineTrue_sound t l h

/-- **`all x in a..=z { b }` is true**, both ends included. -/
theorem all_range {p n env inc lo hi b a z} (l : evalU p n env lo = .ok (.int a)) (h : evalU p n env hi = .ok (.int z))
    (t : affineTrue p a (lastOf z inc) (n + 1) env b = true) :
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) = .ok (.bool true) :=
  (evalU_all_range l h).trans (quant_affine t)

/-- The first number at which `b` is not true decides, as in `quant`. -/
theorem all_range_first {p n env inc lo hi b a z} (x : Int) (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) (inside : a ≤ x ∧ x ≤ lastOf z inc)
    (before : affineTrue p a (x - 1) (n + 1) env b = true) : ∃ rest,
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) =
      quant true (fun v => evalU p (n + 1) (v :: env) b) (.int x :: rest) :=
  ⟨_, by rw [evalU_all_range l h, rangeAll_cut inside.1 inside.2, quant_append (quant_affine before)]⟩

/-- `b` is false at `x`, and true at every number before it. -/
theorem all_range_fails {p n env inc lo hi b a z} (x : Int) (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) (inside : a ≤ x ∧ x ≤ lastOf z inc)
    (before : affineTrue p a (x - 1) (n + 1) env b = true)
    (here : evalU p (n + 1) (.int x :: env) b = .ok (.bool false)) :
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) = .ok (.bool false) := by
  obtain ⟨_, e⟩ := all_range_first x l h inside before
  rw [e]
  simp only [quant, here]

/-- `b` is undefined at `x`, and true at every number before it. -/
theorem all_range_faults {p n env inc lo hi b a z} (x : Int) (l : evalU p n env lo = .ok (.int a))
    (h : evalU p n env hi = .ok (.int z)) (inside : a ≤ x ∧ x ≤ lastOf z inc)
    (before : affineTrue p a (x - 1) (n + 1) env b = true) (here : evalU p (n + 1) (.int x :: env) b = .fault) :
    evalU p (n + 2) env (.all (.op (.range inc) [lo, hi]) b) = .fault := by
  obtain ⟨_, e⟩ := all_range_first x l h inside before
  rw [e]
  simp only [quant, here]

/-! ## One table at a time -/

/-- `gather` for a function that gives lists. -/
def strew {α} (f : α → Res (List V)) : List α → Res (List V)
  | [] => .ok []
  | x :: xs => match f x with
    | .ok a => match strew f xs with
      | .ok b => .ok (a ++ b)
      | .fault => .fault
      | .gap g => .gap g
    | .fault => .fault
    | .gap g => .gap g

/-- The lists that `f` gives for the tables that start with `done` and have an entry of each column after it, in order.
Only one table exists at a time. -/
def sift (f : V → Res V) : List (List V) → List V → Res (List V)
  | [], done => match f (.list done) with
    | .ok (.list xs) => .ok xs
    | .ok _ => bad "collected value"
    | .fault => .fault
    | .gap g => .gap g
  | column :: rest, done => strew (fun entry => sift f rest (done ++ [entry])) column

theorem gather_append {f : V → Res V} : ∀ {xs ys}, gather f (xs ++ ys) = match gather f xs with
    | .ok a => (gather f ys).bind fun b => .ok (a ++ b)
    | .fault => .fault
    | .gap g => .gap g
  | [], ys => by
    simp only [List.nil_append, gather]
    cases gather f ys <;> rfl
  | x :: xs, ys => by
    simp only [List.cons_append, gather]
    cases f x with
    | fault | gap => rfl
    | ok v =>
      cases v with
      | list a =>
        simp only [gather_append (xs := xs)]
        cases gather f xs with
        | fault | gap => rfl
        | ok b =>
          simp only
          cases gather f ys <;> simp [Res.bind]
      | _ => rfl

theorem strew_gather {α} {f : V → Res V} {g : α → Res (List V)} {t : α → List V} : ∀ {xs},
    (∀ x ∈ xs, g x = gather f (t x)) → strew g xs = gather f (xs.flatMap t)
  | [], _ => rfl
  | x :: xs, h => by
    simp only [strew, List.flatMap_cons, gather_append, h x List.mem_cons_self,
      strew_gather (xs := xs) fun y hy => h y (List.mem_cons_of_mem _ hy)]
    cases gather f (t x) with
    | fault | gap => rfl
    | ok => cases gather f (xs.flatMap t) <;> rfl

/-- **`sift` is `gather` over all the tables**: the same list, or the same first fault or gap. -/
theorem sift_gather {f : V → Res V} : ∀ {columns done},
    sift f columns done = gather f ((product columns).map fun t => .list (done ++ t))
  | [], done => by
    simp only [sift, product, List.map_cons, List.map_nil, List.append_nil, gather]
    cases f (.list done) with
    | fault | gap => rfl
    | ok v => cases v <;> simp
  | column :: rest, done => by
    simp only [sift, product, List.map_flatMap, List.map_map]
    refine strew_gather fun entry _ => ?_
    rw [sift_gather (columns := rest)]
    simp [Function.comp_def]

/-- The columns of `maps(ks, vs)`: the entries of each key. -/
def columnsOf (ks vs : List V) : List (List V) := ks.map fun k => vs.map (pairOf k ·)

/-- A comprehension over `maps(ks, vs)`, whatever it comes to. A filter is a body that gives an empty list. -/
theorem evalU_collect_maps {p n env ks vs b keys vals} (k : evalU p n env ks = .ok (.list keys))
    (v : evalU p n env vs = .ok (.list vals)) : evalU p (n + 2) env (.collect (.op .maps [ks, vs]) b) =
      (sift (fun t => evalU p (n + 1) (t :: env) b) (columnsOf keys vals) []).bind fun xs => .ok (.list xs) := by
  have dom : evalU p (n + 1) env (.op .maps [ks, vs]) = .ok (.list (mapsAll keys vals)) := by
    change (evals (evalU p n env) [ks, vs]).bind _ = _
    simp only [evals, k, v]
    rfl
  change (elements (evalU p (n + 1) env _)).bind _ = _
  rw [dom, sift_gather]
  rfl

/-- The comprehension from what `sift` finds. -/
theorem collect_maps {p n env ks vs b keys vals columns xs} (k : evalU p n env ks = .ok (.list keys))
    (v : evalU p n env vs = .ok (.list vals)) (all : columnsOf keys vals = columns)
    (kept : sift (fun t => evalU p (n + 1) (t :: env) b) columns [] = .ok xs) :
    evalU p (n + 2) env (.collect (.op .maps [ks, vs]) b) = .ok (.list xs) := by
  rw [evalU_collect_maps k v, all, kept]
  rfl

theorem collect_maps_fault {p n env ks vs b keys vals columns} (k : evalU p n env ks = .ok (.list keys))
    (v : evalU p n env vs = .ok (.list vals)) (all : columnsOf keys vals = columns)
    (fault : sift (fun t => evalU p (n + 1) (t :: env) b) columns [] = .fault) :
    evalU p (n + 2) env (.collect (.op .maps [ks, vs]) b) = .fault := by
  rw [evalU_collect_maps k v, all, fault]
  rfl

/-! Pieces: the first entry of a column, then the others. -/

theorem sift_nil {f rest done} : sift f ([] :: rest) done = .ok [] := rfl

theorem sift_cons {f entry column rest done a b} (one : sift f rest (done ++ [entry]) = .ok a)
    (others : sift f (column :: rest) done = .ok b) :
    sift f ((entry :: column) :: rest) done = .ok (a ++ b) := by
  simp only [sift] at others
  simp only [sift, strew, one, others]

/-- A fault at a table is one of the whole, whatever comes after it. -/
theorem sift_fault {f entry column rest done} (one : sift f rest (done ++ [entry]) = .fault) :
    sift f ((entry :: column) :: rest) done = .fault := by
  simp only [sift, strew, one]

/-- Tables before a fault that have none do not hide it. -/
theorem sift_later {f entry column rest done a} (one : sift f rest (done ++ [entry]) = .ok a)
    (others : sift f (column :: rest) done = .fault) : sift f ((entry :: column) :: rest) done = .fault := by
  simp only [sift] at others
  simp only [sift, strew, one, others]

/-! ## Steps between the pieces -/

theorem evalU_nullary {p n env f b} (body : nth p.funcs f = some b) :
    evalU p (n + 1) env (.call f []) = evalU p n [] b := by
  change evCall p _ env f [] = _
  simp only [evCall, evals, Res.bind, body, frame]
  rfl

theorem evalU_op {p n env o e v} (h : evalU p n env e = .ok v) :
    evalU p (n + 1) env (.op o [e]) = applyU o [v] := by
  change (evals (evalU p n env) [e]).bind _ = _
  simp only [evals, h]
  rfl

theorem evalU_op_fault {p n env o e es} (h : evalU p n env e = .fault) :
    evalU p (n + 1) env (.op o (e :: es)) = .fault := by
  change (evals (evalU p n env) (e :: es)).bind _ = _
  simp only [evals, h]
  rfl

theorem evalU_op2 {p n env o d e v w} (h : evalU p n env d = .ok v) (k : evalU p n env e = .ok w) :
    evalU p (n + 1) env (.op o [d, e]) = applyU o [v, w] := by
  change (evals (evalU p n env) [d, e]).bind _ = _
  simp only [evals, h, k]
  rfl

theorem evalU_collect {p n env d b xs ys} (dom : evalU p n env d = .ok (.list xs))
    (each : gather (fun v => evalU p n (v :: env) b) xs = .ok ys) :
    evalU p (n + 1) env (.collect d b) = .ok (.list ys) := by
  change (elements (evalU p n env d)).bind _ = _
  rw [dom]
  change (gather (fun v => evalU p n (v :: env) b) xs).bind _ = _
  rw [each]
  rfl

theorem evalU_collect_fault {p n env d b} (dom : evalU p n env d = .fault) :
    evalU p (n + 1) env (.collect d b) = .fault := by
  change (elements (evalU p n env d)).bind _ = _
  rw [dom]
  rfl

theorem gather_cons {f : V → Res V} {x xs a b} (h : f x = .ok (.list a)) (k : gather f xs = .ok b) :
    gather f (x :: xs) = .ok (a ++ b) := by
  simp only [gather, h, k]

/-! ## Results -/

theorem AssumeContext.BeforeU.none {c : AssumeContext} : c.BeforeU 0 := fun j hj => absurd hj (Nat.not_lt_zero j)

theorem AssumeContext.BeforeU.next {c : AssumeContext} {i} (h : c.BeforeU i) (at_ : c.AtU i .holds) :
    c.BeforeU (i + 1) := fun j hj => by
  rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | rfl
  · exact h j hj
  · exact at_

/-- What the evaluator finds under its budgets serves here as well. -/
theorem AssumeContext.At.meant {c : AssumeContext} {i v} (h : c.At i v) : c.AtU i v :=
  AtBy.mono (fun _ _ => AssumeContext.answer_meant) h

/-- Entry `i` calls function `f`, which means `v`. -/
theorem AssumeContext.atU_of {c : AssumeContext} {i k x f r v} (here : c.assumptions[i]? = some ⟨k, x, f⟩)
    (runs : evalU c.prog budget [] (.call f []) = r) (is : predOf r = .verdict v) : c.AtU i v :=
  ⟨_, here, by rw [AssumeContext.answerU, runs, is]⟩

theorem checkedU {g m c n} (read : readA g m = .ok c) (len : c.assumptions.length = n + 1)
    (all : c.BeforeU (n + 1)) : AssumeU g m .assumptionsChecked :=
  ⟨c, read, fun none => by simp [none] at len, len ▸ all⟩

theorem failsU {g m c i} (read : readA g m = .ok c) (before : c.BeforeU i) (at_ : c.AtU i .fails) :
    AssumeU g m (.assumptionFalse i) := ⟨c, read, before, at_⟩

theorem faultsU {g m c i} (read : readA g m = .ok c) (before : c.BeforeU i) (at_ : c.AtU i .faults) :
    AssumeU g m (.assumptionFault i) := ⟨c, read, before, at_⟩

/-- No outcome is what the model means here. This is stronger than `SilentA`. -/
def SilentU (g : Graph) (m : String) : Prop := ∀ out, ¬ AssumeU g m out

theorem SilentU.silentA {g m} (h : SilentU g m) : SilentA g m := fun out k => h out k.meant

/-- A gap that is not about a range or `maps` stays one. -/
theorem silentU_of {g m c i a why} (read : readA g m = .ok c) (before : c.BeforeU i)
    (here : c.assumptions[i]? = some a) (gap : c.answerU a = .gap why) : SilentU g m := by
  rintro out ⟨d, r, gives⟩
  cases Except.ok.inj (read.symm.trans r)
  exact BeforeBy.unverified before here gap out gives

end F0.V11
