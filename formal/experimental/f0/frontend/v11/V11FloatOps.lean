import V11FloatCodec

/-!
# Division, square roots, whole numbers and the typed operations

What each operation of `eval` gives: a value of its type (`eval_typed`), rounded once from the exact
result (`nearest_spec` for a quotient, `nearestRoot_spec` for a root) or exact (`rem_exact`,
`integral_exact`, `toInt_iff`).
-/

namespace F0.V11.Ieee

/-! ## Results are canonical -/

theorem canonical_zero {w : Width} {n} : canonical w (signed w n 0) = true := canonical_signed (Nat.zero_le _)

theorem div_num_canonical (w : Width) (x y : Num) : canonical w (x.div w y) = true := by
  cases x <;> cases y <;> simp only [Num.div]
  all_goals first
    | exact canonical_nan
    | exact canonical_inf
    | exact canonical_zero
    | (repeat' split) <;> first | exact canonical_nan | exact canonical_inf | exact round_canonical ..

theorem rem_num_canonical {w : Width} {x : Num} (h : Valid w x) (y : Num) : canonical w (x.rem w y) = true := by
  cases x <;> cases y <;> simp only [Num.rem]
  all_goals first
    | exact canonical_nan
    | exact canonical_pack h
    | split <;> first | exact canonical_nan | exact ofUnits_canonical ..

theorem sqrt_num_canonical (w : Width) (x : Num) : canonical w (x.sqrt w) = true := by
  cases x <;> simp only [Num.sqrt]
  · exact canonical_nan
  · split
    · exact canonical_nan
    · exact canonical_inf (n := false)
  · split
    · exact canonical_zero
    · split
      · exact canonical_nan
      · exact canonical_signed (n := false) (Nat.min_le_right _ _)

theorem through_canonical {w : Width} {f : Width → Num → Num → Nat} {a b : Nat}
    (h : ∀ x y, Valid w x → canonical w (f w x y) = true) (ha : a < 2 ^ w.bits) :
    canonical w (through w f a b) = true := by
  unfold through
  split
  · exact convert_canonical ..
  · exact h _ _ (unpack_valid ha)

theorem div_canonical {w : Width} {a : Nat} (b : Nat) (ha : a < 2 ^ w.bits) : canonical w (div w a b) = true :=
  through_canonical (fun _ _ _ => div_num_canonical ..) ha
theorem rem_canonical {w : Width} {a : Nat} (b : Nat) (ha : a < 2 ^ w.bits) : canonical w (rem w a b) = true :=
  through_canonical (fun _ _ h => rem_num_canonical h _) ha
theorem sqrt_canonical {w : Width} {a : Nat} (ha : a < 2 ^ w.bits) : canonical w (sqrt w a) = true :=
  through_canonical (fun _ _ _ => sqrt_num_canonical ..) ha

theorem abs_canonical {w : Width} {a : Nat} (ha : a < 2 ^ w.bits) : canonical w (abs w a) = true := by
  have := unpack_valid ha
  refine canonical_pack ?_
  cases h : unpack w a <;> rw [h] at this <;> exact this

theorem integral_canonical (w : Width) (t : Toward) (x : Num) : canonical w (x.integral w t) = true := by
  cases x
  · exact canonical_nan
  · exact canonical_inf
  · exact round_canonical ..

theorem fromInt_canonical (w : Width) (z : Int) : canonical w (fromInt w z) = true := by
  unfold fromInt
  split
  · exact convert_canonical ..
  · exact ofUnits_canonical ..

theorem cast_canonical {v w : Width} {a : Nat} (h : canonical v a = true) : canonical w (cast v w a) = true := by
  unfold cast
  split
  · rename_i e; exact e ▸ h
  · exact convert_canonical ..

theorem minNum_canonical {w : Width} {a b : Nat} (ha : canonical w a = true) (hb : canonical w b = true) :
    canonical w (minNum w a b) = true := by
  unfold minNum; (repeat' split) <;> assumption
theorem maxNum_canonical {w : Width} {a b : Nat} (ha : canonical w a = true) (hb : canonical w b = true) :
    canonical w (maxNum w a b) = true := by
  unfold maxNum; (repeat' split) <;> assumption

/-! ## Every operation is typed -/

theorem toInt_ok {w : Width} {a : Nat} {z : Int} (h : toInt w a = .ok z) : (Val.int z).ok = true := by
  unfold toInt Num.toInt at h
  split at h
  · dsimp only at h
    generalize (_ : Nat) / 2 ^ w.unit = q at h
    split at h <;> split at h <;> cases h
    · rename_i k
      have k := Nat.ble_eq.mp k
      cases q with
      | zero => rfl
      | succ q => exact Nat.blt_eq.mpr k
    · assumption
  · cases h

def Typed (w : Width) (o : Op) (as : List Val) : Prop := as.map Val.kind = o.takes w ∧ as.all Val.ok = true

theorem two_floats {as : List Val} {v w : Width} (h : as.map Val.kind = [.float v, .float w]) :
    ∃ a b, as = [.float v a, .float w b] := by
  match as, h with
  | [.float _ a, .float _ b], h => simp [Val.kind] at h; exact ⟨a, b, by rw [h.1, h.2]⟩
theorem one_float {as : List Val} {w : Width} (h : as.map Val.kind = [.float w]) : ∃ a, as = [.float w a] := by
  match as, h with
  | [.float _ a], h => simp [Val.kind] at h; exact ⟨a, by rw [h]⟩
theorem one_bits {as : List Val} {n : Nat} (h : as.map Val.kind = [.bits n]) : ∃ a, as = [.bits n a] := by
  match as, h with
  | [.bits _ a], h => simp [Val.kind] at h; exact ⟨a, by rw [h]⟩
theorem one_int {as : List Val} (h : as.map Val.kind = [.int]) : ∃ z, as = [.int z] := by
  match as, h with
  | [.int z], _ => exact ⟨z, rfl⟩

theorem ok_two {w : Width} {a b : Nat} (h : [Val.float w a, .float w b].all Val.ok = true) :
    canonical w a = true ∧ canonical w b = true := by simpa [Val.ok] using h
theorem ok_one {w : Width} {a : Nat} (h : [Val.float w a].all Val.ok = true) : canonical w a = true := by
  simpa [Val.ok] using h
theorem fits {w : Width} {a : Nat} (h : canonical w a = true) : a < 2 ^ w.bits := (canonical_iff.mp h).1

/-- On arguments of its kinds an operation gives a value of its kind. Only `toInt` can fault. -/
theorem eval_typed {w : Width} {o : Op} {as : List Val} (h : Typed w o as) :
    (∃ v, eval w o as = .val v ∧ v.kind = o.gives w ∧ v.ok = true) ∨
      o = .toInt ∧ ∃ f, eval w o as = .fault f := by
  have run : eval w o as = apply w o as := ite_eq_left h
  rw [run]
  obtain ⟨kinds, oks⟩ := h
  cases o with
  | add => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, add_canonical ..⟩
  | sub => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, sub_canonical ..⟩
  | mul => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, mul_canonical ..⟩
  | div => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, div_canonical _ (fits (ok_two oks).1)⟩
  | rem => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rem_canonical _ (fits (ok_two oks).1)⟩
  | min => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, minNum_canonical (ok_two oks).1 (ok_two oks).2⟩
  | max => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, maxNum_canonical (ok_two oks).1 (ok_two oks).2⟩
  | neg => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, neg_canonical (ok_one oks)⟩
  | abs => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, abs_canonical (fits (ok_one oks))⟩
  | floor => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, integral_canonical ..⟩
  | ceil => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, integral_canonical ..⟩
  | round => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, integral_canonical ..⟩
  | trunc => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, integral_canonical ..⟩
  | sqrt => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, sqrt_canonical (fits (ok_one oks))⟩
  | eq => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | ne => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | lt => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | le => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | gt => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | ge => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | totalEq => obtain ⟨a, b, rfl⟩ := two_floats kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | isNaN => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | isInfinite => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | isFinite => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, rfl⟩
  | toBits => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, Nat.blt_eq.mpr (fits (ok_one oks))⟩
  | fromBits => obtain ⟨a, rfl⟩ := one_bits kinds; exact .inl ⟨_, rfl, rfl, ofBits_canonical ..⟩
  | cast v => obtain ⟨a, rfl⟩ := one_float kinds; exact .inl ⟨_, rfl, rfl, cast_canonical (ok_one oks)⟩
  | fromInt => obtain ⟨z, rfl⟩ := one_int kinds; exact .inl ⟨_, rfl, rfl, fromInt_canonical ..⟩
  | toInt =>
    obtain ⟨a, rfl⟩ := one_float kinds
    simp only [apply]
    cases h : toInt w a with
    | ok z => exact .inl ⟨_, rfl, rfl, toInt_ok h⟩
    | error f => exact .inr ⟨trivial, _, rfl⟩
  | nan => obtain rfl := List.map_eq_nil_iff.mp kinds; exact .inl ⟨_, rfl, rfl, canonical_nan⟩
  | inf => obtain rfl := List.map_eq_nil_iff.mp kinds; exact .inl ⟨_, rfl, rfl, canonical_inf (n := false)⟩
  | negInf => obtain rfl := List.map_eq_nil_iff.mp kinds; exact .inl ⟨_, rfl, rfl, canonical_inf (n := true)⟩

/-- A gap is a wrong number of arguments, a wrong kind or no value of the kind, and nothing else. -/
theorem eval_gap {w : Width} {o p : Op} {as : List Val} : eval w o as = .gap p ↔ ¬ Typed w o as ∧ p = o := by
  by_cases h : Typed w o as
  · constructor
    · intro g
      rcases eval_typed h with ⟨v, e, _⟩ | ⟨_, f, e⟩ <;> rw [e] at g <;> cases g
    · exact fun c => absurd h c.1
  · have : eval w o as = .gap o := ite_eq_right h
    rw [this]
    simp [h, eq_comm]

/-! ## Square roots -/

/-- `root` is the whole part of the square root. -/
theorem root_spec : ∀ k n, n < 4 ^ k → root k n * root k n ≤ n ∧ n < (root k n + 1) * (root k n + 1)
  | 0, n, h => by simp at h; subst h; simp [root]
  | k + 1, n, h => by
    rw [Nat.pow_succ] at h
    obtain ⟨lo, hi⟩ := root_spec k (n / 4) (by omega)
    unfold root
    dsimp only
    generalize root k (n / 4) = r at *
    have a : 2 * r * (2 * r) = 4 * (r * r) := by rw [Nat.mul_mul_mul_comm]
    have b : (r + 1) * (r + 1) = r * r + 2 * r + 1 := by rw [Nat.mul_add, Nat.add_mul]; omega
    have c : (2 * r + 1) * (2 * r + 1) = 4 * (r * r) + 4 * r + 1 := by
      rw [Nat.mul_add, Nat.add_mul, a]; omega
    have d : (2 * r + 1 + 1) * (2 * r + 1 + 1) = 4 * (r * r) + 8 * r + 4 := by
      rw [Nat.mul_add, Nat.add_mul (2 * r + 1), c]; omega
    split
    · rename_i h; rw [Nat.ble_eq] at h; rw [d]; omega
    · rename_i h; rw [Nat.ble_eq] at h; rw [a]; omega

/-- A number of the width lies on the grid of a full significand, or outside it. -/
theorem grid {w : Width} {e r f t : Nat} (fills : e = 0 ∨ 2 ^ w.frac ≤ r) (ht : t < 2 * 2 ^ w.frac) :
    t * 2 ^ f ≤ r * 2 ^ e ∨ (r + 1) * 2 ^ e ≤ t * 2 ^ f := by
  by_cases h : e ≤ f
  · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
    have : t * 2 ^ (e + g) = t * 2 ^ g * 2 ^ e := by rw [Nat.pow_add]; ac_rfl
    rw [this]
    rcases Nat.lt_or_ge r (t * 2 ^ g) with c | c
    · exact .inr (Nat.mul_le_mul_right _ c)
    · exact .inl (Nat.mul_le_mul_right _ c)
  · left
    have full : 2 ^ w.frac ≤ r := fills.resolve_left (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, e = g + 1 := ⟨e - 1, by omega⟩
    refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt ht)
      (Nat.pow_le_pow_right (n := 2) (by decide) (show f ≤ g by omega))) ?_
    refine Nat.le_trans (Nat.le_of_eq ?_) (Nat.mul_le_mul_right _ full)
    rw [Nat.pow_succ]; ac_rfl

theorem four_pow (e : Nat) : 4 ^ e = 2 ^ e * 2 ^ e := Nat.mul_pow 2 2 e

/-- The quotient of `nearestRoot`: a full significand below the root, and the next one above. -/
theorem rootPart_spec (w : Width) (n : Nat) :
    let e := n.log2 / 2 - w.frac
    let r := root (w.frac + 1) (n / 4 ^ e)
    r * 2 ^ e * (r * 2 ^ e) ≤ n ∧ n < (r + 1) * 2 ^ e * ((r + 1) * 2 ^ e) ∧
      (e = 0 ∨ 2 ^ w.frac ≤ r) ∧ r < 2 * 2 ^ w.frac := by
  dsimp only
  generalize he : n.log2 / 2 - w.frac = e
  have pos : 0 < 4 ^ e := Nat.pow_pos (by decide)
  have hi : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
  have small : n / 4 ^ e < 4 ^ (w.frac + 1) := by
    rw [Nat.div_lt_iff_lt_mul pos, ← Nat.pow_add, show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨lo, up⟩ := root_spec _ _ small
  generalize root (w.frac + 1) (n / 4 ^ e) = r at *
  have sq : ∀ x, x * 2 ^ e * (x * 2 ^ e) = x * x * 4 ^ e := fun x => by rw [four_pow]; ac_rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [sq]; exact (Nat.le_div_iff_mul_le pos).mp lo
  · rw [sq]; exact (Nat.div_lt_iff_lt_mul pos).mp up
  · by_cases c : e = 0
    · exact .inl c
    right
    have big : 4 ^ w.frac ≤ n / 4 ^ e := by
      rw [Nat.le_div_iff_mul_le pos, ← Nat.pow_add, show 4 = 2 ^ 2 from rfl, ← Nat.pow_mul]
      have nz : n ≠ 0 := fun z => by subst z; simp at he; omega
      exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (by omega)) (Nat.log2_self_le nz)
    rw [four_pow] at big
    exact Nat.le_of_lt_succ (Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt big up))
  · rw [four_pow (w.frac + 1), two_frac] at small
    exact Nat.mul_self_lt_mul_self_iff.mp (Nat.lt_of_le_of_lt lo small)

/-- roundTiesToEven for a root. The midpoint `(x + y) / 2` between the result `x` and another number
`y` of the width is on the other side of the root, so `y` is not nearer. -/
theorem nearestRoot_spec {w : Width} {n f t : Nat} (ht : t < 2 * 2 ^ w.frac) :
    let (e, s) := nearestRoot w n
    let x := s * 2 ^ e
    let y := t * 2 ^ f
    (y < x → (x + y) * (x + y) ≤ 4 * n ∧ ((x + y) * (x + y) = 4 * n → s % 2 = 0)) ∧
      (x < y → 4 * n ≤ (x + y) * (x + y) ∧ ((x + y) * (x + y) = 4 * n → s % 2 = 0)) := by
  obtain ⟨lo, hi, fills, _⟩ := rootPart_spec w n
  simp only [nearestRoot]
  generalize n.log2 / 2 - w.frac = e at *
  generalize root (w.frac + 1) (n / 4 ^ e) = r at *
  have g := grid (f := f) fills ht
  have next : (r + 1) * 2 ^ e = r * 2 ^ e + 2 ^ e := Nat.succ_mul ..
  have mid : (2 * r + 1) * 2 ^ e = r * 2 ^ e + (r + 1) * 2 ^ e := by rw [← Nat.add_mul]; congr 1; omega
  have pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have dbl : ∀ x : Nat, (x + x) * (x + x) = 4 * (x * x) := fun x => by
    rw [Nat.mul_add, Nat.add_mul]; omega
  rw [mid]
  generalize t * 2 ^ f = y at *
  split
  · rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq] at c
    generalize r * 2 ^ e = x at *
    generalize (r + 1) * 2 ^ e = z at *
    constructor
    · intro l
      have a := Nat.mul_self_lt_mul_self (show x + y < x + x by omega)
      rw [dbl] at a
      constructor <;> intros <;> omega
    · intro l
      have a := Nat.mul_self_le_mul_self (show x + z ≤ x + y by omega)
      refine ⟨by omega, fun q => ?_⟩
      exact c.2.resolve_left (fun k => k (by omega))
  · rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq] at c
    generalize hx : r * 2 ^ e = x at *
    generalize (r + 1) * 2 ^ e = z at *
    constructor
    · intro l
      have a := Nat.mul_self_le_mul_self (show z + y ≤ x + z by omega)
      refine ⟨by omega, fun q => ?_⟩
      by_cases k : 4 * n = (x + z) * (x + z)
      · by_cases p : r % 2 = 0
        · exact absurd ⟨by omega, .inr p⟩ c
        · omega
      · exact absurd ⟨by omega, .inl k⟩ c
    · intro l
      have a := Nat.mul_self_lt_mul_self (show z + z < z + y by omega)
      rw [dbl] at a
      constructor <;> intros <;> omega

/-- A root is never too large, and the packed result has its value. -/
theorem sqrt_fits {w : Width} {e s : Nat} (h : Valid w (.fin false e s)) (hs : s ≠ 0) :
    let p := nearestRoot w (s * 2 ^ e * 2 ^ w.unit)
    ∃ f t, unpack w (Num.sqrt w (.fin false e s)) = .fin false f t ∧ t * 2 ^ f = p.2 * 2 ^ p.1 := by
  obtain ⟨sig, le⟩ := valid_sig h
  obtain ⟨_, _, fills, up⟩ := rootPart_spec w (s * 2 ^ e * 2 ^ w.unit)
  have z : Nat.beq s 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact hs
  have low : (s * 2 ^ e * 2 ^ w.unit).log2 / 2 - w.frac < w.top := by
    have lt : s * 2 ^ e * 2 ^ w.unit < 2 ^ (w.frac + 1 + w.top + w.unit) := by
      rw [Nat.pow_add, Nat.pow_add, two_frac]
      exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_lt_of_le
        (Nat.mul_lt_mul_of_pos_right sig (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))) (Nat.pow_pos (by decide))
    have nz : s * 2 ^ e * 2 ^ w.unit ≠ 0 :=
      Nat.mul_ne_zero (Nat.mul_ne_zero hs (Nat.ne_of_gt (Nat.pow_pos (by decide)))) (Nat.ne_of_gt (Nat.pow_pos (by decide)))
    have := (Nat.log2_lt nz).mpr lt
    generalize Nat.log2 _ = l at *
    cases w <;> simp only [Width.frac, Width.unit, Width.top, Width.expo] at * <;> omega
  simp only [Num.sqrt, z, Bool.false_eq_true, ite_false, nearestRoot]
  generalize (s * 2 ^ e * 2 ^ w.unit).log2 / 2 - w.frac = f at *
  have := pow_frac_pos w
  apply pack_fits (n := false)
  · split <;> omega
  · split <;> omega
  · exact below rfl (by split <;> omega) low

/-! ## What is exact -/

/-- A whole number of units that the width can hold is not rounded. -/
theorem ofUnits_exact {w : Width} {n : Bool} {z : Int} {k j : Nat} (value : z.natAbs = k * 2 ^ j)
    (sig : k ≤ 2 * 2 ^ w.frac) (low : z.natAbs < 2 * 2 ^ w.frac * 2 ^ w.top)
    (sign : z ≠ 0 → decide (z < 0) = n) : ∃ e s, unpack w (ofUnits w n z) = .fin n e s ∧ units n e s = z := by
  rw [ofUnits_eq]
  by_cases c : z = 0
  · subst c
    have pos : 0 < w.inf := by cases w <;> decide
    refine ⟨0, 0, ?_, by cases n <;> simp [units]⟩
    rw [ite_eq_left rfl, unpack_signed (Nat.lt_trans pos (inf_lt w)), magnitude_fin pos, finite_low (pow_frac_pos w)]
  · rw [ite_eq_right c, sign c]
    obtain ⟨e, s, u, v⟩ := round_exact (n := n) (den := 1) (by decide) value sig low
    rw [Nat.mul_one] at u
    refine ⟨e, s, u, ?_⟩
    have sign := sign c
    unfold units
    rw [v]
    cases n <;> simp at sign ⊢ <;> omega

theorem units_neg {n e s} (h : units n e s ≠ 0) : decide (units n e s < 0) = n := by
  unfold units at h ⊢
  generalize s * 2 ^ e = x at *
  cases n <;> simp at h ⊢ <;> omega

/-- The remainder is that of the exact quotient cut toward zero. Nothing is rounded. -/
theorem rem_exact {w : Width} {a b : Bool} {e s f t : Nat} (hx : Valid w (.fin a e s))
    (hy : Valid w (.fin b f t)) (ht : t ≠ 0) :
    ∃ g r, unpack w (Num.rem w (.fin a e s) (.fin b f t)) = .fin a g r ∧
      units a g r = (units a e s).tmod (units b f t) := by
  obtain ⟨hs, he⟩ := valid_sig hx
  obtain ⟨ht', _⟩ := valid_sig hy
  have z : Nat.beq t 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact ht
  simp only [Num.rem, z, Bool.false_eq_true, ite_false]
  have abs : ((units a e s).tmod (units b f t)).natAbs = s * 2 ^ e % (t * 2 ^ f) := by
    rw [Int.natAbs_tmod, units_natAbs, units_natAbs]
  have le : s * 2 ^ e % (t * 2 ^ f) ≤ s * 2 ^ e := Nat.mod_le ..
  have low : s * 2 ^ e < 2 * 2 ^ w.frac * 2 ^ w.top := Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right hs (Nat.pow_pos (by decide)))
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) he))
  have form : ∃ k j, s * 2 ^ e % (t * 2 ^ f) = k * 2 ^ j ∧ k ≤ 2 * 2 ^ w.frac := by
    rcases Nat.le_total f e with h | h <;> obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
    · refine ⟨s * 2 ^ g % t, f, ?_, ?_⟩
      · rw [Nat.pow_add, Nat.mul_comm (2 ^ f), ← Nat.mul_assoc, Nat.mul_mod_mul_right]
      · have := Nat.mod_lt (s * 2 ^ g) (Nat.pos_of_ne_zero ht); omega
    · refine ⟨s % (t * 2 ^ g), e, ?_, ?_⟩
      · rw [Nat.pow_add, Nat.mul_comm (2 ^ e), ← Nat.mul_assoc, Nat.mul_mod_mul_right]
      · have := Nat.mod_le s (t * 2 ^ g); omega
  obtain ⟨k, j, value, sig⟩ := form
  refine ofUnits_exact (abs.trans value) sig (by omega) fun nz => ?_
  have nz' : units a e s ≠ 0 := fun c => nz (by rw [c, Int.zero_tmod])
  have sg := Int.sign_tmod (units a e s) (units b f t)
  split at sg
  · exact absurd (Int.sign_eq_zero_iff_zero.mp sg) nz
  · refine (decide_eq_decide.mpr ?_).trans (units_neg nz')
    rw [← Int.sign_eq_neg_one_iff_neg, sg, Int.sign_eq_neg_one_iff_neg]

theorem whole_le {w : Width} {t : Toward} {n : Bool} {x : Nat} :
    t.whole w n x ≤ x / 2 ^ w.unit + 1 := by unfold Toward.whole; split <;> omega

theorem whole_exact {w : Width} {t : Toward} {n : Bool} {q : Nat} : t.whole w n (q * 2 ^ w.unit) = q := by
  have pos : 0 < 2 ^ w.unit := Nat.pow_pos (by decide)
  have : t.away n q 0 (2 ^ w.unit) = false := by
    have b : Nat.beq 0 (2 ^ w.unit) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    have c : Nat.blt (2 ^ w.unit) 0 = false := rfl
    cases t <;> simp [Toward.away, b, c]
  simp [Toward.whole, Nat.mul_div_cancel _ pos, this]

/-- The whole number that `t` chooses is a number of the width, with the sign of the argument. -/
theorem integral_exact {w : Width} {t : Toward} {n : Bool} {e s : Nat} (h : Valid w (.fin n e s)) :
    ∃ f r, unpack w (Num.integral w t (.fin n e s)) = .fin n f r ∧
      r * 2 ^ f = t.whole w n (s * 2 ^ e) * 2 ^ w.unit := by
  obtain ⟨hs, he⟩ := valid_sig h
  have form : ∃ k j, t.whole w n (s * 2 ^ e) * 2 ^ w.unit = k * 2 ^ j ∧ k ≤ 2 * 2 ^ w.frac ∧ j ≤ w.top ∧
      (k < 2 * 2 ^ w.frac ∨ j < w.top) := by
    rcases Nat.lt_or_ge e w.unit with c | c
    · refine ⟨_, w.unit, rfl, ?_, Nat.le_of_lt (unit_lt w), .inr (unit_lt w)⟩
      have : s * 2 ^ e / 2 ^ w.unit ≤ 2 ^ w.frac := by
        refine Nat.div_le_of_le_mul ?_
        have := Nat.mul_le_mul (Nat.le_of_lt hs) (Nat.pow_le_pow_right (n := 2) (by decide) (show e ≤ w.unit - 1 by omega))
        have two : 2 ^ w.unit = 2 * 2 ^ (w.unit - 1) := by
          rw [Nat.mul_comm, ← Nat.pow_succ]; congr 1; omega
        rw [two]
        refine Nat.le_trans this (Nat.le_of_eq ?_); ac_rfl
      have := whole_le (w := w) (t := t) (n := n) (x := s * 2 ^ e)
      have := pow_frac_pos w
      omega
    · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le c
      have : s * 2 ^ (w.unit + g) = s * 2 ^ g * 2 ^ w.unit := by rw [Nat.pow_add]; ac_rfl
      refine ⟨s, w.unit + g, ?_, by omega, he, .inl hs⟩
      rw [this, whole_exact]
  obtain ⟨k, j, value, sig, le, lt⟩ := form
  have low : t.whole w n (s * 2 ^ e) * 2 ^ w.unit < 2 * 2 ^ w.frac * 2 ^ w.top := by
    rcases lt with lt | lt
    · rw [value]
      exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right lt (Nat.pow_pos (by decide)))
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) le))
    · exact below value sig lt
  have := round_exact (n := n) (den := 1) (by decide) value sig low
  rwa [Nat.mul_one] at this

/-- Which whole number that is, for `± x` units: `floor` and `ceil` are by the sign, `trunc` goes toward
zero, and `round` to the nearest, of two to the even one. -/
theorem whole_spec (w : Width) (n : Bool) (x : Nat) :
    let u := 2 ^ w.unit
    (Toward.zero.whole w n x * u ≤ x ∧ x < Toward.zero.whole w n x * u + u) ∧
    (if n then x ≤ Toward.down.whole w n x * u ∧ Toward.down.whole w n x * u < x + u
      else Toward.down.whole w n x * u ≤ x ∧ x < Toward.down.whole w n x * u + u) ∧
    (if n then Toward.up.whole w n x * u ≤ x ∧ x < Toward.up.whole w n x * u + u
      else x ≤ Toward.up.whole w n x * u ∧ Toward.up.whole w n x * u < x + u) ∧
    2 * dist x (Toward.even.whole w n x * u) ≤ u ∧
      (2 * dist x (Toward.even.whole w n x * u) = u → Toward.even.whole w n x % 2 = 0) := by
  have pos : 0 < 2 ^ w.unit := Nat.pow_pos (by decide)
  have parts := Nat.div_add_mod x (2 ^ w.unit)
  have small := Nat.mod_lt x pos
  rw [Nat.mul_comm] at parts
  have pick : ∀ t : Toward,
      t.away n (x / 2 ^ w.unit) (x % 2 ^ w.unit) (2 ^ w.unit) = true ∧ t.whole w n x = x / 2 ^ w.unit + 1 ∨
      ¬ t.away n (x / 2 ^ w.unit) (x % 2 ^ w.unit) (2 ^ w.unit) = true ∧ t.whole w n x = x / 2 ^ w.unit := by
    intro t; unfold Toward.whole; split
    · exact .inl ⟨‹_›, rfl⟩
    · exact .inr ⟨‹_›, rfl⟩
  simp only [dist]
  generalize x / 2 ^ w.unit = q at *
  generalize x % 2 ^ w.unit = r at *
  generalize 2 ^ w.unit = u at *
  have next : (q + 1) * u = q * u + u := Nat.succ_mul ..
  have zero : Nat.beq r 0 = decide (r = 0) := by rw [Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_eq]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases pick .zero with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> simp [Toward.away] at c <;> omega
  · rcases pick .down with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> cases n <;> simp [Toward.away, zero] at c ⊢ <;> omega
  · rcases pick .up with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;> cases n <;> simp [Toward.away, zero] at c ⊢ <;> omega
  · rcases pick .even with ⟨c, e⟩ | ⟨c, e⟩ <;> rw [e] <;>
      simp only [Toward.away, Bool.or_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq] at c <;> omega

/-- `toInt` cuts toward zero, and is an error exactly outside `[-2^63, 2^63)`. -/
theorem toInt_iff {w : Width} {n : Bool} {e s : Nat} {z : Int} :
    Num.toInt w (.fin n e s) = .ok z ↔
      z = (units n e s).tdiv (Int.ofNat (2 ^ w.unit)) ∧ -(2 ^ 63) ≤ z ∧ z < 2 ^ 63 := by
  have cut : (units n e s).tdiv (Int.ofNat (2 ^ w.unit)) =
      if n then -Int.ofNat (s * 2 ^ e / 2 ^ w.unit) else Int.ofNat (s * 2 ^ e / 2 ^ w.unit) := by
    cases n
    · rfl
    · simp only [units, ite_true, Int.neg_tdiv]; rfl
  rw [cut]
  simp only [Num.toInt]
  generalize s * 2 ^ e / 2 ^ w.unit = q
  cases n <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> split <;> rename_i h <;>
    simp only [Nat.ble_eq, Nat.blt_eq] at h <;> simp <;> omega

theorem toInt_range {w : Width} {n : Bool} {e s : Nat} {f : Fault} (h : Num.toInt w (.fin n e s) = .error f) :
    f = .range := by
  simp only [Num.toInt] at h
  split at h <;> split at h <;> cases h <;> rfl

/-! ## Through `f64` -/

/-- `x.to_f64()` is exact, so `from_f64` is the only rounding of a conversion. -/
theorem viaF64_cast {v : Width} {g : Nat} (h : Holds v .f64 g) (w : Width) {a : Nat} (ha : a < 2 ^ v.bits) :
    convert .f64 w (convert v .f64 a) = convert v w a := by
  have wider := convert_wider h ha
  generalize convert v .f64 a = b at *
  unfold convert
  cases hx : unpack v a <;> cases hy : unpack .f64 b <;> rw [hx, hy] at wider <;> simp only [Wider] at wider
  · rw [wider]
  · obtain ⟨rfl, value⟩ := wider
    dsimp only
    rw [value, unit_split h, Nat.mul_right_comm]
    exact round_scale (Nat.pow_pos (by decide))

theorem nearest_valid {w : Width} {n : Bool} {e s : Nat} (h : Valid w (.fin n e s)) :
    nearest w (s * 2 ^ e) 1 = (e, s) := by
  have exp : (s * 2 ^ e).log2 - w.frac = e := by
    rcases h with ⟨rfl, h⟩ | ⟨_, lo, hi⟩
    · by_cases z : s = 0
      · subst z; simp
      · have := (Nat.log2_lt z).mpr h
        rw [Nat.pow_zero, Nat.mul_one]; omega
    · rw [← two_frac] at hi
      have nz : s * 2 ^ e ≠ 0 := Nat.ne_of_gt (Nat.mul_pos (Nat.lt_of_lt_of_le (pow_frac_pos w) lo) (Nat.pow_pos (by decide)))
      have a : w.frac + e ≤ (s * 2 ^ e).log2 := (Nat.le_log2 nz).mpr (by
        rw [Nat.pow_add]; exact Nat.mul_le_mul_right _ lo)
      have b : (s * 2 ^ e).log2 < w.frac + 1 + e := (Nat.log2_lt nz).mpr (by
        rw [Nat.pow_add]; exact Nat.mul_lt_mul_of_pos_right hi (Nat.pow_pos (by decide)))
      omega
  have pos : 0 < 2 ^ e := Nat.pow_pos (by decide)
  have z : Nat.beq 0 (2 ^ e) = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  simp [nearest, exp, Nat.mul_div_cancel _ pos, z]

theorem round_valid {w : Width} {n : Bool} {e s : Nat} (h : Valid w (.fin n e s)) :
    round w n (s * 2 ^ e) 1 = pack w (.fin n e s) := by
  simp only [round, nearest_valid h, pack]
  rw [show Nat.min _ w.inf = _ from Nat.min_eq_left (Nat.le_of_lt (valid_lt h))]

theorem round_scale_one {w : Width} {n : Bool} {num k : Nat} (hk : 0 < k) :
    round w n (num * k) k = round w n num 1 := by
  have := round_scale (w := w) (n := n) (num := num) (den := 1) hk
  rwa [Nat.one_mul] at this

/-- Rust takes the remainder of two `f16` in `f64`. It is the remainder in `f16`. -/
theorem rem_small {v : Width} {g : Nat} (h : Holds v .f64 g) (hv : v.small = true)
    (room : 2 * 2 ^ v.frac * 2 ^ v.top ≤ 2 * 2 ^ Width.f64.frac) {a b : Nat} (ha : a < 2 ^ v.bits)
    (hb : b < 2 ^ v.bits) : rem v a b = (unpack v a).rem v (unpack v b) := by
  have wa := convert_wider h ha
  have wb := convert_wider h hb
  have va := unpack_valid ha
  have va' := unpack_valid (canonical_iff.mp (convert_canonical v .f64 a)).1
  have zero : ∀ {s e t f : Nat}, t * 2 ^ f = s * 2 ^ e * 2 ^ g → Nat.beq t 0 = Nat.beq s 0 := by
    intro s e t f h
    have : t * 2 ^ f = 0 ↔ s * 2 ^ e * 2 ^ g = 0 := by rw [h]
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
    simpa [Nat.mul_eq_zero] using this
  have ipow : (0 : Int) < Int.ofNat (2 ^ g) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  unfold rem through
  rw [ite_eq_left hv]
  generalize unpack .f64 (convert v .f64 a) = x' at *
  generalize unpack .f64 (convert v .f64 b) = y' at *
  generalize unpack v a = x at *
  generalize unpack v b = y at *
  cases x <;> cases x' <;> simp only [Wider] at wa <;> cases y <;> cases y' <;>
    simp only [Wider] at wb <;> simp only [Num.rem]
  any_goals exact convert_nan
  · obtain ⟨rfl, hx⟩ := wa
    simp only [convert, unpack_pack va']
    rw [hx, unit_split h, ← round_valid va, Nat.mul_right_comm, Nat.mul_assoc]
    exact round_scale_one (Nat.mul_pos (Nat.pow_pos (by decide)) (Nat.pow_pos (by decide)))
  · obtain ⟨rfl, hx⟩ := wa
    obtain ⟨rfl, hy⟩ := wb
    rw [zero hy]
    split
    · exact convert_nan
    · rw [units_wider hx, units_wider hy, Int.mul_comm _ (Int.ofNat _), Int.mul_comm _ (Int.ofNat _),
        Int.mul_tmod_mul_of_pos _ _ ipow, Int.mul_comm]
      refine back_units h ?_
      rw [Int.natAbs_tmod, units_natAbs, units_natAbs]
      obtain ⟨hs, he⟩ := valid_sig va
      exact Nat.le_trans (Nat.mod_le ..) (Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hs)
        (Nat.pow_le_pow_right (by decide) he)) room)

/-! ## The smaller and the larger -/

theorem cmp_swap {w : Width} {a b : Nat} : cmp w b a = (cmp w a b).map Ordering.swap := by
  unfold cmp
  cases unpack w a <;> cases unpack w b <;> simp [Num.cmp, icmp_swap]
  · rename_i m n; cases m <;> cases n <;> rfl
  · split <;> rfl
  · split <;> rfl

theorem zero_bits {w : Width} {a : Nat} (ha : a < 2 ^ w.bits) (h : isZero w a = true) : a = 0 ∨ a = w.sign := by
  have na : isNaN w a = false := by
    unfold isZero at h; unfold isNaN; split <;> simp_all
  obtain ⟨n, m, e, _, _, c⟩ := ordered_cases ha na
  unfold isZero at h
  rcases c with ⟨_, u⟩ | ⟨_, f, s, u, v⟩ <;> rw [u] at h
  · cases h
  · obtain rfl := Nat.beq_eq.mp h
    have : size w m = size w 0 := by
      rw [size_zero]; unfold units at v; cases n <;> simp at v <;> omega
    obtain rfl := eq_of_size this
    cases n
    · exact .inl e
    · exact .inr e

theorem minNum_nan {w : Width} {a b : Nat} : (isNaN w a = true → minNum w a b = b ∧ maxNum w a b = b) ∧
    (isNaN w b = true → isNaN w a = false → minNum w a b = a ∧ maxNum w a b = a) := by
  constructor
  · intro h; simp [minNum, maxNum, h]
  · intro h k; simp [minNum, maxNum, h, k]

/-- Without a NaN they are the smaller and the larger in the total order, so `-0.0` is below `+0.0`
and the order of the arguments does not matter. -/
theorem minNum_key {w : Width} {a b : Nat} (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (na : isNaN w a = false) (nb : isNaN w b = false) :
    key w (minNum w a b) = (if key w a ≤ key w b then key w a else key w b) ∧
      key w (maxNum w a b) = (if key w a ≤ key w b then key w b else key w a) := by
  have hs : 0 < w.sign := Nat.pow_pos (by decide)
  have pos : Nat.ble w.sign 0 = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  have self : Nat.ble w.sign w.sign = true := Nat.ble_eq.mpr (Nat.le_refl _)
  obtain ⟨o, h⟩ : ∃ o, cmp w a b = o := ⟨_, rfl⟩
  match o with
  | none => rcases cmp_none.mp h with c | c <;> simp_all
  | some .lt =>
    have := Int.le_of_lt (key_lt ha hb h)
    simp [minNum, maxNum, na, nb, lt, gt, eq, h, this]
  | some .gt =>
    have := key_lt hb ha (by rw [cmp_swap, h]; rfl)
    have : ¬ key w a ≤ key w b := by omega
    simp [minNum, maxNum, na, nb, lt, gt, eq, h, this]
  | some .eq =>
    simp only [minNum, maxNum, na, nb, lt, gt, eq, h]
    rcases key_eq ha hb h with rfl | ⟨za, zb⟩
    · simp
    · rcases zero_bits ha za with rfl | rfl <;> rcases zero_bits hb zb with rfl | rfl <;> simp [key, pos, self]

end F0.V11.Ieee
