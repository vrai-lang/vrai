import V11FloatRound

/-!
# Results are canonical, and a wider width agrees

Rust compares every width in `f64`, and adds, subtracts and multiplies `f8` and `f16` in `f64` before
it rounds back. For both, the wider calculation is exact, so there is only one rounding.

`whole` is the earlier meaning of floats in `V11Core`: whole numbers up to `2^24`, as integers. Its
sums, differences and comparisons are those of this file.
-/

namespace F0.V11.Ieee

/-! ## Results are canonical -/

theorem ofUnits_eq {w : Width} {n : Bool} {z : Int} : ofUnits w n z =
    if z = 0 then signed w n 0 else round w (decide (z < 0)) z.natAbs 1 := by
  match z with
  | .ofNat 0 => rfl
  | .ofNat (k + 1) =>
    have a : ¬ (Int.ofNat (k + 1) = 0) := by simp; omega
    have b : decide (Int.ofNat (k + 1) < 0) = false := by simp; omega
    rw [ite_eq_right a, b]; rfl
  | .negSucc k =>
    have a : ¬ (Int.negSucc k = 0) := by simp
    have b : decide (Int.negSucc k < 0) = true := by simp [Int.negSucc_lt_zero]
    rw [ite_eq_right a, b]; rfl

theorem inf_pos (w : Width) : 0 < w.inf := by cases w <;> decide
theorem canonical_zero {w : Width} {n} : canonical w (signed w n 0) = true := canonical_signed (inf_pos w)

theorem ofUnits_canonical (w : Width) (n : Bool) (z : Int) : canonical w (ofUnits w n z) = true := by
  rw [ofUnits_eq]
  split
  · exact canonical_zero
  · exact round_canonical ..

theorem add_num_canonical (w : Width) (x y : Num) : canonical w (x.add w y) = true := by
  cases x <;> cases y <;> simp only [Num.add]
  all_goals first
    | exact canonical_nan
    | exact canonical_inf
    | exact ofUnits_canonical ..
    | (split <;> first | exact canonical_nan | exact canonical_inf)

theorem add_canonical (w : Width) (a b : Nat) : canonical w (add w a b) = true := add_num_canonical ..
theorem sub_canonical (w : Width) (a b : Nat) : canonical w (sub w a b) = true := add_num_canonical ..

theorem mul_canonical (w : Width) (a b : Nat) : canonical w (mul w a b) = true := by
  unfold mul
  cases unpack w a <;> cases unpack w b <;> simp only [Num.mul]
  all_goals first
    | exact canonical_nan
    | exact canonical_inf
    | exact round_canonical ..
    | (split <;> first | exact canonical_nan | exact canonical_inf)

theorem valid_neg {w : Width} {x : Num} (h : Valid w x) : Valid w x.neg := by cases x <;> exact h

theorem neg_canonical {w : Width} {a : Nat} (h : canonical w a = true) : canonical w (neg w a) = true :=
  canonical_pack (valid_neg (unpack_valid (canonical_iff.mp h).1))

theorem neg_neg {w : Width} {a : Nat} (h : canonical w a = true) : neg w (neg w a) = a := by
  have v := unpack_valid (canonical_iff.mp h).1
  unfold neg
  rw [unpack_pack (valid_neg v)]
  have : (unpack w a).neg.neg = unpack w a := by cases unpack w a <;> simp [Num.neg]
  rw [this, pack_unpack h]

theorem convert_canonical (v w : Width) (a : Nat) : canonical w (convert v w a) = true := by
  unfold convert
  split
  · exact canonical_nan
  · exact canonical_inf
  · exact round_canonical ..

/-! ## NaN and the zeros -/

theorem cmp_none {w : Width} {a b : Nat} : cmp w a b = none ↔ isNaN w a = true ∨ isNaN w b = true := by
  unfold cmp isNaN
  cases unpack w a <;> cases unpack w b <;> simp [Num.cmp]

/-- With a NaN on either side, `!=` is true and every other comparison is false. -/
theorem unordered {w : Width} {a b : Nat} (h : isNaN w a = true ∨ isNaN w b = true) :
    eq w a b = false ∧ ne w a b = true ∧ lt w a b = false ∧ le w a b = false ∧ gt w a b = false ∧
      ge w a b = false := by
  have := cmp_none.mpr h
  simp [eq, ne, lt, le, gt, ge, this]

theorem zeros_equal (w : Width) : eq w (signed w true 0) 0 = true ∧ signed w true 0 ≠ 0 := by
  cases w <;> decide +kernel

/-! ## The same number in a wider width -/

/-- `y` is `x` with units that are `2^g` times smaller. -/
def Wider (g : Nat) : Num → Num → Prop
  | .nan, .nan => True
  | .inf m, .inf n => m = n
  | .fin m e s, .fin n f t => m = n ∧ t * 2 ^ f = s * 2 ^ e * 2 ^ g
  | _, _ => False

theorem units_natAbs {n e s} : (units n e s).natAbs = s * 2 ^ e := by
  cases n
  · rfl
  · exact Int.natAbs_neg _

theorem units_wider {g m e s f t} (h : t * 2 ^ f = s * 2 ^ e * 2 ^ g) :
    units m f t = units m e s * Int.ofNat (2 ^ g) := by
  cases m <;> simp only [units, h, Bool.false_eq_true, ite_true, ite_false] <;>
    simp [Int.natCast_mul, Int.neg_mul]

/-- What makes `w` a wider width than `v`, `g` being the ratio of the units. -/
structure Holds (v w : Width) (g : Nat) : Prop where
  inf : w.hasInf = true
  frac : v.frac ≤ w.frac
  unit : v.unit + g = w.unit
  top : v.top + g < w.top

theorem f8_f64 : Holds .f8 .f64 1065 := by constructor <;> decide +kernel
theorem f16_f64 : Holds .f16 .f64 1050 := by constructor <;> decide +kernel
theorem f32_f64 : Holds .f32 .f64 925 := by constructor <;> decide +kernel

theorem valid_sig {w : Width} {n e s} (h : Valid w (.fin n e s)) : s < 2 * 2 ^ w.frac ∧ e ≤ w.top := by
  have := pow_frac_pos w
  rcases h with ⟨rfl, h⟩ | ⟨h, l, k⟩
  · constructor <;> omega
  · refine ⟨k, Nat.le_of_not_lt fun c => ?_⟩
    have c := Nat.mul_le_mul_right (2 ^ w.frac) c
    have := over_bounds w
    rw [inf_eq] at h
    rw [Nat.succ_mul] at c
    omega

/-- A number of the width is below its limit. -/
theorem valid_low {w : Width} {n e s} (h : Valid w (.fin n e s)) : s * 2 ^ e < w.limit := by
  refine Nat.lt_of_not_le fun c => Nat.not_le_of_lt (valid_lt h) ((over_pair ?_ ?_).mpr c)
  · exact Nat.le_of_lt (valid_sig h).1
  · rcases h with ⟨h, _⟩ | ⟨_, h, _⟩
    · exact .inl h
    · exact .inr h

theorem below {w : Width} {t f x : Nat} (hx : x = t * 2 ^ f) (ht : t ≤ 2 * 2 ^ w.frac) (hf : f < w.top) :
    x < w.limit := by
  subst hx
  have two : 0 < 2 ^ w.top := Nat.pow_pos (by decide)
  refine Nat.lt_of_le_of_lt ?_ (Nat.mul_lt_mul_of_pos_right (over_bounds w).1 two)
  refine Nat.le_trans (Nat.mul_le_mul ht (Nat.pow_le_pow_right (n := 2) (by decide) (show f ≤ w.top - 1 by omega))) ?_
  rw [show w.top = w.top - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]
  exact Nat.le_of_eq (by ac_rfl)

theorem unit_split {v w : Width} {g} (h : Holds v w g) : 2 ^ w.unit = 2 ^ v.unit * 2 ^ g := by
  rw [← h.unit, Nat.pow_add]

theorem convert_wider {v w : Width} {g : Nat} (h : Holds v w g) {a : Nat} (ha : a < 2 ^ v.bits) :
    Wider g (unpack v a) (unpack w (convert v w a)) := by
  have valid := unpack_valid ha
  unfold convert
  cases eq : unpack v a with
  | nan =>
    have := unpack_pack (w := w) (x := .nan) trivial
    simp only [pack] at this
    simp only [this, Wider]
  | inf n =>
    have := unpack_pack (w := w) (x := .inf n) h.inf
    simp only [pack] at this
    simp only [this, Wider]
  | fin n e s =>
    rw [eq] at valid
    obtain ⟨hs, he⟩ := valid_sig valid
    have sig : s ≤ 2 * 2 ^ w.frac := by
      have := Nat.pow_le_pow_right (n := 2) (by decide) h.frac; omega
    have hx : s * 2 ^ e * 2 ^ g = s * 2 ^ (e + g) := by rw [Nat.pow_add, Nat.mul_assoc]
    obtain ⟨f, t, u, value⟩ := round_exact (n := n) (Nat.pow_pos (n := v.unit) (by decide : 0 < 2)) hx sig
      (below hx sig (by have := h.top; omega))
    dsimp only
    rw [unit_split h, Nat.mul_comm (2 ^ v.unit), ← Nat.mul_assoc, u]
    exact ⟨rfl, value⟩

theorem icmp_scale {a b k : Int} (hk : 0 < k) : icmp (a * k) (b * k) = icmp a b := by
  have lt : ∀ a b : Int, icmp (a * k) (b * k) = .lt ↔ icmp a b = .lt := fun a b => by
    rw [icmp_lt, icmp_lt]; exact Int.mul_lt_mul_right hk
  cases h : icmp a b
  · exact (lt a b).mpr h
  · rw [icmp_eq.mp h]; exact icmp_eq.mpr rfl
  · have : icmp b a = .lt := by rw [← icmp_swap, h]; rfl
    rw [← icmp_swap, (lt b a).mpr this]; rfl

theorem cmp_wider {g : Nat} {x y x' y' : Num} (hx : Wider g x x') (hy : Wider g y y') :
    x'.cmp y' = x.cmp y := by
  cases x <;> cases x' <;> simp only [Wider] at hx <;> cases y <;> cases y' <;>
    simp only [Wider] at hy <;> simp only [Num.cmp]
  · rw [hx, hy]
  · rw [hx]
  · rw [hy]
  · obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    rw [units_wider hx, units_wider hy, icmp_scale]
    exact Int.ofNat_lt.mpr (Nat.pow_pos (by decide))

/-- Comparing in `f64`, as Rust does, is comparing. -/
theorem viaF64_cmp {v : Width} {g : Nat} (h : Holds v .f64 g) {a b : Nat} (ha : a < 2 ^ v.bits)
    (hb : b < 2 ^ v.bits) : cmp .f64 (convert v .f64 a) (convert v .f64 b) = cmp v a b :=
  cmp_wider (convert_wider h ha) (convert_wider h hb)

/-! ## `f16` through `f64` -/

theorem round_zero (w : Width) (n : Bool) {den : Nat} : round w n 0 den = signed w n 0 := by
  simp [round, nearest, clip_low (inf_pos w)]

/-- A sum that the wider width holds is rounded once, on the way back. -/
theorem back_units {v w : Width} {g : Nat} (h : Holds v w g) {n : Bool} {z : Int}
    (hz : z.natAbs ≤ 2 * 2 ^ w.frac) :
    convert w v (ofUnits w n (z * Int.ofNat (2 ^ g))) = ofUnits v n z := by
  have pow : 0 < 2 ^ g := Nat.pow_pos (by decide)
  have ipow : (0 : Int) < Int.ofNat (2 ^ g) := Int.ofNat_lt.mpr pow
  rw [ofUnits_eq, ofUnits_eq]
  by_cases c : z = 0
  · subst c
    have := unpack_signed (n := n) (Nat.lt_of_le_of_lt (Nat.zero_le _) (inf_lt w))
    have low := finite_low (n := n) (pow_frac_pos w)
    have pos := inf_pos w
    simp only [Int.zero_mul, ite_true]
    simp only [convert, this, magnitude_fin pos, low, Nat.zero_mul, round_zero]
  · have d : z * Int.ofNat (2 ^ g) ≠ 0 := Int.mul_ne_zero c (Int.ne_of_gt ipow)
    have s : decide (z * Int.ofNat (2 ^ g) < 0) = decide (z < 0) := by
      rw [decide_eq_decide]
      have := Int.mul_lt_mul_right (b := z) (c := 0) ipow
      rwa [Int.zero_mul] at this
    have a : (z * Int.ofNat (2 ^ g)).natAbs = z.natAbs * 2 ^ g := by rw [Int.natAbs_mul]; rfl
    rw [ite_eq_right c, ite_eq_right d, s, a]
    obtain ⟨e, s, u, value⟩ := round_exact (n := decide (z < 0)) (den := 1) (f := g) (by decide) rfl hz
      (below rfl hz (by have := h.top; omega))
    rw [Nat.mul_one] at u
    simp only [convert, u, value]
    rw [unit_split h, Nat.mul_assoc, Nat.mul_comm (2 ^ g)]
    have := round_scale (w := v) (n := decide (z < 0)) (num := z.natAbs) (den := 1)
      (k := 2 ^ v.unit * 2 ^ g) (Nat.mul_pos (Nat.pow_pos (by decide)) pow)
    rwa [Nat.one_mul] at this

theorem convert_nan {v w : Width} : convert v w v.nan = w.nan := by
  have := unpack_pack (w := v) (x := .nan) trivial
  simp only [pack] at this
  simp only [convert, this]

theorem convert_inf {v w : Width} {n} (h : v.hasInf = true) : convert v w (v.big n) = w.big n := by
  have := unpack_pack (w := v) (x := .inf n) h
  simp only [pack] at this
  simp only [convert, this]

theorem add_wider {v w : Width} {g : Nat} (h : Holds v w g)
    (room : 2 * (2 * 2 ^ v.frac * 2 ^ v.top) ≤ 2 * 2 ^ w.frac) {x y x' y' : Num}
    (vx : Valid v x) (vy : Valid v y) (hx : Wider g x x') (hy : Wider g y y') :
    convert w v (x'.add w y') = x.add v y := by
  have size : ∀ {n e s}, Valid v (.fin n e s) → s * 2 ^ e ≤ 2 * 2 ^ v.frac * 2 ^ v.top := fun h =>
    Nat.mul_le_mul (Nat.le_of_lt (valid_sig h).1) (Nat.pow_le_pow_right (by decide) (valid_sig h).2)
  cases x <;> cases x' <;> simp only [Wider] at hx <;> cases y <;> cases y' <;>
    simp only [Wider] at hy <;> simp only [Num.add]
  any_goals exact convert_nan
  · rw [hx, hy]; split
    · exact convert_inf h.inf
    · exact convert_nan
  · rw [hx]; exact convert_inf h.inf
  · rw [hy]; exact convert_inf h.inf
  · obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    rw [units_wider hx, units_wider hy, ← Int.add_mul]
    refine back_units h ?_
    refine Nat.le_trans (Int.natAbs_add_le _ _) ?_
    rw [units_natAbs, units_natAbs]
    have := size vx
    have := size vy
    omega

theorem mul_wider {v w : Width} {g k : Nat} (h : Holds v w g) (split : g = v.unit + k)
    (room : 2 * 2 ^ v.frac * (2 * 2 ^ v.frac) ≤ 2 * 2 ^ w.frac) (high : v.top + v.top + k < w.top)
    {x y x' y' : Num} (vx : Valid v x) (vy : Valid v y) (hx : Wider g x x') (hy : Wider g y y') :
    convert w v (x'.mul w y') = x.mul v y := by
  have zero : ∀ {s e t f : Nat}, t * 2 ^ f = s * 2 ^ e * 2 ^ g → Nat.beq t 0 = Nat.beq s 0 := by
    intro s e t f h
    have : t * 2 ^ f = 0 ↔ s * 2 ^ e * 2 ^ g = 0 := by rw [h]
    rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq]
    simpa [Nat.mul_eq_zero] using this
  cases x <;> cases x' <;> simp only [Wider] at hx <;> cases y <;> cases y' <;>
    simp only [Wider] at hy <;> simp only [Num.mul]
  any_goals exact convert_nan
  · rw [hx, hy]; exact convert_inf h.inf
  · rw [hx, hy.1, zero hy.2]; split
    · exact convert_nan
    · exact convert_inf h.inf
  · rw [hx.1, hy, zero hx.2]; split
    · exact convert_nan
    · exact convert_inf h.inf
  · rename_i m e s m' e' s' n f t n' f' t'
    obtain ⟨rfl, hx⟩ := hx
    obtain ⟨rfl, hy⟩ := hy
    obtain ⟨hs, he⟩ := valid_sig vx
    obtain ⟨ht, hf⟩ := valid_sig vy
    have sig : s * t ≤ 2 * 2 ^ w.frac :=
      Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt hs) (Nat.le_of_lt ht)) room
    have num : s' * 2 ^ e' * (t' * 2 ^ f') = s * t * 2 ^ (e + f + k) * 2 ^ w.unit := by
      rw [hx, hy, unit_split h, Nat.pow_add, Nat.pow_add, split, Nat.pow_add]; ac_rfl
    obtain ⟨a, b, u, value⟩ := round_exact (n := m != n) (Nat.pow_pos (n := w.unit) (by decide : 0 < 2))
      rfl sig (below rfl sig (show e + f + k < w.top by omega))
    rw [num]
    simp only [convert, u, value]
    have num : s * t * 2 ^ (e + f + k) * 2 ^ v.unit = s * 2 ^ e * (t * 2 ^ f) * 2 ^ g := by
      rw [Nat.pow_add, Nat.pow_add, split, Nat.pow_add]; ac_rfl
    rw [num, unit_split h, round_scale (Nat.pow_pos (by decide))]

theorem wider_neg {g x x'} (h : Wider g x x') : Wider g x.neg x'.neg := by
  cases x <;> cases x' <;> simp_all [Wider, Num.neg]

section
variable {v : Width} (small : v.small = true) {a b : Nat} (ha : a < 2 ^ v.bits) (hb : b < 2 ^ v.bits)
include small ha hb

/-- `FloatVal::from_f64(v, a.to_f64() + b.to_f64())` is the sum rounded once, for `f8` and `f16`. -/
theorem viaF64_add : convert .f64 v (add .f64 (convert v .f64 a) (convert v .f64 b)) = add v a b := by
  cases v <;> first | cases small | skip
  · exact add_wider f8_f64 (by decide +kernel) (unpack_valid ha) (unpack_valid hb)
      (convert_wider f8_f64 ha) (convert_wider f8_f64 hb)
  · exact add_wider f16_f64 (by decide +kernel) (unpack_valid ha) (unpack_valid hb)
      (convert_wider f16_f64 ha) (convert_wider f16_f64 hb)

theorem viaF64_sub : convert .f64 v (sub .f64 (convert v .f64 a) (convert v .f64 b)) = sub v a b := by
  cases v <;> first | cases small | skip
  · exact add_wider f8_f64 (by decide +kernel) (unpack_valid ha) (valid_neg (unpack_valid hb))
      (convert_wider f8_f64 ha) (wider_neg (convert_wider f8_f64 hb))
  · exact add_wider f16_f64 (by decide +kernel) (unpack_valid ha) (valid_neg (unpack_valid hb))
      (convert_wider f16_f64 ha) (wider_neg (convert_wider f16_f64 hb))

theorem viaF64_mul : convert .f64 v (mul .f64 (convert v .f64 a) (convert v .f64 b)) = mul v a b := by
  cases v <;> first | cases small | skip
  · exact mul_wider (k := 1056) f8_f64 (by decide) (by decide +kernel) (by decide +kernel) (unpack_valid ha)
      (unpack_valid hb) (convert_wider f8_f64 ha) (convert_wider f8_f64 hb)
  · exact mul_wider (k := 1026) f16_f64 (by decide) (by decide +kernel) (by decide +kernel) (unpack_valid ha)
      (unpack_valid hb) (convert_wider f16_f64 ha) (convert_wider f16_f64 hb)
end

/-! ## The whole numbers of `V11Core.exact` -/

theorem whole_unpack {w : Width} {z : Int} (h : z.natAbs ≤ 2 ^ (w.frac + 1)) :
    ∃ e s, unpack w (whole w z) = .fin (decide (z < 0)) e s ∧
      units (decide (z < 0)) e s = z * Int.ofNat (2 ^ w.unit) := by
  rw [two_frac] at h
  have pow : 0 < 2 ^ w.unit := Nat.pow_pos (by decide)
  have ipow : (0 : Int) < Int.ofNat (2 ^ w.unit) := Int.ofNat_lt.mpr pow
  unfold whole
  rw [ofUnits_eq]
  by_cases c : z = 0
  · subst c
    have := unpack_signed (n := false) (Nat.lt_of_le_of_lt (Nat.zero_le _) (inf_lt w))
    have pos := inf_pos w
    refine ⟨0, 0, ?_, by simp [units]⟩
    simp only [Int.zero_mul, ite_true, this, magnitude_fin pos, finite_low (pow_frac_pos w)]
    rfl
  · have d : z * Int.ofNat (2 ^ w.unit) ≠ 0 := Int.mul_ne_zero c (Int.ne_of_gt ipow)
    have s : decide (z * Int.ofNat (2 ^ w.unit) < 0) = decide (z < 0) := by
      rw [decide_eq_decide]
      have := Int.mul_lt_mul_right (b := z) (c := 0) ipow
      rwa [Int.zero_mul] at this
    have a : (z * Int.ofNat (2 ^ w.unit)).natAbs = z.natAbs * 2 ^ w.unit := by rw [Int.natAbs_mul]; rfl
    rw [ite_eq_right d, s, a]
    obtain ⟨e, s, u, value⟩ := round_exact (n := decide (z < 0)) (den := 1) (by decide) rfl h
      (below rfl h (unit_lt w))
    rw [Nat.mul_one] at u
    refine ⟨e, s, u, ?_⟩
    have := units_wider (m := decide (z < 0)) (e := 0) (s := z.natAbs) (g := w.unit) (f := e) (t := s)
      (by rw [value]; simp)
    rw [this]
    congr 1
    by_cases n : z < 0 <;> simp [units, n] <;> omega

theorem whole_add {w : Width} {a b : Int} (ha : a.natAbs ≤ 2 ^ (w.frac + 1))
    (hb : b.natAbs ≤ 2 ^ (w.frac + 1)) : add w (whole w a) (whole w b) = whole w (a + b) := by
  obtain ⟨e, s, u, p⟩ := whole_unpack ha
  obtain ⟨f, t, v, q⟩ := whole_unpack hb
  unfold add
  rw [u, v]
  simp only [Num.add]
  rw [p, q, ← Int.add_mul, whole, ofUnits_eq, ofUnits_eq]
  split
  · rename_i z
    have ipow : Int.ofNat (2 ^ w.unit) ≠ 0 :=
      Int.ne_of_gt (Int.ofNat_lt.mpr (Nat.pow_pos (by decide)))
    have : a + b = 0 := (Int.mul_eq_zero.mp z).resolve_right ipow
    have : (decide (a < 0) && decide (b < 0)) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; omega
    rw [this]
  · rfl

theorem whole_sub {w : Width} {a b : Int} (ha : a.natAbs ≤ 2 ^ (w.frac + 1))
    (hb : b.natAbs ≤ 2 ^ (w.frac + 1)) : sub w (whole w a) (whole w b) = whole w (a - b) := by
  obtain ⟨e, s, u, p⟩ := whole_unpack ha
  obtain ⟨f, t, v, q⟩ := whole_unpack hb
  have q' : units (!decide (b < 0)) f t = -b * Int.ofNat (2 ^ w.unit) := by
    rw [Int.neg_mul, ← q]; cases decide (b < 0) <;> simp [units]
  unfold sub
  rw [u, v]
  simp only [Num.neg, Num.add]
  rw [p, q', ← Int.add_mul, ← Int.sub_eq_add_neg, whole, ofUnits_eq, ofUnits_eq]
  split
  · rename_i z
    have ipow : Int.ofNat (2 ^ w.unit) ≠ 0 :=
      Int.ne_of_gt (Int.ofNat_lt.mpr (Nat.pow_pos (by decide)))
    have : a - b = 0 := (Int.mul_eq_zero.mp z).resolve_right ipow
    have : (decide (a < 0) && !decide (b < 0)) = false := by
      rw [← Bool.not_eq_true, Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq,
        decide_eq_false_iff_not]; omega
    rw [this]
  · rfl

theorem whole_cmp {w : Width} {a b : Int} (ha : a.natAbs ≤ 2 ^ (w.frac + 1))
    (hb : b.natAbs ≤ 2 ^ (w.frac + 1)) : cmp w (whole w a) (whole w b) = some (icmp a b) := by
  obtain ⟨e, s, u, p⟩ := whole_unpack ha
  obtain ⟨f, t, v, q⟩ := whole_unpack hb
  unfold cmp
  rw [u, v]
  have ipow : (0 : Int) < Int.ofNat (2 ^ w.unit) := Int.ofNat_lt.mpr (Nat.pow_pos (by decide))
  simp only [Num.cmp]
  rw [p, q, icmp_scale ipow]

end F0.V11.Ieee
