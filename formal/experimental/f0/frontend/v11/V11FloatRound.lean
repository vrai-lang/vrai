import V11Float

/-!
# Rounding is correct

`nearest_spec` is the definition of IEEE 754 roundTiesToEven, with an exponent that has no upper
limit: no significand of the width, at any exponent, is nearer than the result, and if another one
is as near the result is even. `over_iff` is its definition of overflow. `viaF64_add`, `viaF64_sub`
and `viaF64_mul` say that Rust's `f16`, which calculates in `f64` and rounds again, agrees.
-/

namespace F0.V11.Ieee

/-! ## The constants -/

theorem frac_pos (w : Width) : 0 < w.frac := by cases w <;> decide
theorem pow_frac_pos (w : Width) : 0 < 2 ^ w.frac := Nat.pow_pos (by decide)
/-- The first significand that is too large for the highest exponent. `f8` has none for 15 / 8. -/
def Width.over : Width → Nat | .f8 => 15 | w => 2 * 2 ^ w.frac
/-- What the first result that is too large would be, if exponents went on. For `f8` it is 480, so that
464 is a tie, and goes to 448. -/
def Width.limit (w : Width) : Nat := w.over * 2 ^ w.top
theorem inf_eq (w : Width) : w.inf = w.top * 2 ^ w.frac + w.over := by cases w <;> decide
theorem over_bounds (w : Width) : 2 ^ w.frac < w.over ∧ w.over ≤ 2 * 2 ^ w.frac := by cases w <;> decide
theorem bits_eq (w : Width) : 2 ^ w.bits = 2 * w.sign := by cases w <;> decide
theorem nan_ge (w : Width) : w.inf ≤ w.nan ∧ (w.hasInf = true → w.inf < w.nan) := by cases w <;> decide
theorem nan_lt (w : Width) : w.nan < w.sign := by cases w <;> decide
theorem unit_lt (w : Width) : w.unit < w.top := by cases w <;> decide
theorem inf_lt (w : Width) : w.inf < w.sign := Nat.lt_of_le_of_lt (nan_ge w).1 (nan_lt w)
theorem two_frac (w : Width) : 2 ^ (w.frac + 1) = 2 * 2 ^ w.frac := by rw [Nat.pow_succ]; omega

/-- The bits that the standard and Rust give. -/
theorem constants :
    (Width.f8.sign, Width.f8.inf, Width.f8.nan) = (0x80, 0x7F, 0x7F) ∧
    (Width.f16.sign, Width.f16.inf, Width.f16.nan) = (0x8000, 0x7C00, 0x7E00) ∧
    (Width.f32.sign, Width.f32.inf, Width.f32.nan) = (0x80000000, 0x7F800000, 0x7FC00000) ∧
    (Width.f64.sign, Width.f64.inf, Width.f64.nan) =
      (0x8000000000000000, 0x7FF0000000000000, 0x7FF8000000000000) := by decide +kernel

/-! ## Bits and numbers -/

theorem finite_low {w : Width} {n s} (h : s < 2 ^ w.frac) : finite w n s = .fin n 0 s := by
  simp [finite, Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]

theorem finite_high {w : Width} {n e s} (h : 2 ^ w.frac ≤ s) (k : s < 2 * 2 ^ w.frac) :
    finite w n (e * 2 ^ w.frac + s) = .fin n e s := by
  have pos := pow_frac_pos w
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  have lt : t < 2 ^ w.frac := by omega
  have eq : e * 2 ^ w.frac + (2 ^ w.frac + t) = t + (e + 1) * 2 ^ w.frac := by
    rw [Nat.add_mul]; omega
  rw [eq]
  simp [finite, Nat.add_mul_div_right _ _ pos, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt]

/-- Numbers with one form each. -/
def Valid (w : Width) : Num → Prop
  | .fin _ e s => e = 0 ∧ s < 2 ^ w.frac ∨ e * 2 ^ w.frac + s < w.inf ∧ 2 ^ w.frac ≤ s ∧ s < 2 * 2 ^ w.frac
  | .inf _ => w.hasInf = true
  | .nan => True

theorem valid_lt {w : Width} {n e s} (h : Valid w (.fin n e s)) : e * 2 ^ w.frac + s < w.inf := by
  rcases h with ⟨rfl, h⟩ | ⟨h, _, _⟩
  · have := over_bounds w; rw [inf_eq]; omega
  · exact h

theorem finite_valid {w : Width} {n m} (h : m < w.inf) :
    Valid w (finite w n m) ∧ pack w (finite w n m) = signed w n m := by
  have pos := pow_frac_pos w
  have split := Nat.div_add_mod m (2 ^ w.frac)
  have small := Nat.mod_lt m pos
  unfold finite
  split
  · rename_i e
    rw [e] at split
    exact ⟨.inl ⟨rfl, small⟩, by simp only [pack]; congr 1; omega⟩
  · rename_i k e
    rw [e, Nat.mul_comm, Nat.succ_mul] at split
    exact ⟨.inr ⟨by omega, by omega, by omega⟩, by simp only [pack]; congr 1; omega⟩

theorem unpack_signed {w : Width} {n m} (h : m < w.sign) :
    unpack w (signed w n m) = magnitude w n m := by
  cases n
  · have : Nat.ble w.sign m = false := by
      rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    simp [unpack, signed, this]
  · have : Nat.ble w.sign (w.sign + m) = true := by rw [Nat.ble_eq]; omega
    simp [unpack, signed, this]

theorem magnitude_fin {w : Width} {n m} (h : m < w.inf) : magnitude w n m = finite w n m := by
  have : Nat.ble w.inf m = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
  simp [magnitude, this]

theorem magnitude_inf {w : Width} {n} (h : w.hasInf = true) : magnitude w n w.inf = .inf n := by
  simp [magnitude, h]

theorem magnitude_nan {w : Width} {n m} (h : w.inf ≤ m) (k : w.hasInf = true → w.inf < m) :
    magnitude w n m = .nan := by
  have a : Nat.ble w.inf m = true := by rw [Nat.ble_eq]; omega
  cases c : w.hasInf
  · simp [magnitude, a, c]
  · have := k c
    have b : Nat.beq m w.inf = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
    simp [magnitude, a, b]

/-- A magnitude is a number, an infinity or a NaN. -/
theorem magnitude_cases (w : Width) (m : Nat) :
    m < w.inf ∨ m = w.inf ∧ w.hasInf = true ∨ w.inf ≤ m ∧ (w.hasInf = true → w.inf < m) := by
  cases w.hasInf <;> simp <;> omega

theorem big_inf {w : Width} {n} (h : w.hasInf = true) : w.big n = signed w n w.inf := by simp [Width.big, h]

theorem unpack_pack {w : Width} {x : Num} (h : Valid w x) : unpack w (pack w x) = x := by
  cases x with
  | nan =>
    have := unpack_signed (n := false) (nan_lt w)
    simpa [signed, pack, magnitude_nan (nan_ge w).1 (nan_ge w).2] using this
  | inf n => rw [pack, big_inf h, unpack_signed (inf_lt w), magnitude_inf h]
  | fin n e s =>
    have lt := valid_lt h
    rw [pack, unpack_signed (Nat.lt_trans lt (inf_lt w)), magnitude_fin lt]
    rcases h with ⟨rfl, h⟩ | ⟨_, h, k⟩
    · simpa using finite_low h
    · exact finite_high h k

/-- Bits are a sign and a magnitude. -/
theorem split_sign {w : Width} {b} (h : b < 2 ^ w.bits) : ∃ n m, m < w.sign ∧ b = signed w n m := by
  rw [bits_eq] at h
  by_cases k : b < w.sign
  · exact ⟨false, b, k, rfl⟩
  · exact ⟨true, b - w.sign, by omega, by simp [signed]; omega⟩

theorem signed_lt {w : Width} {n m} (h : m < w.sign) : signed w n m < 2 ^ w.bits := by
  rw [bits_eq]; cases n <;> simp [signed] <;> omega

theorem canonical_iff {w : Width} {b} :
    canonical w b = true ↔ b < 2 ^ w.bits ∧ (unpack w b = .nan → b = w.nan) := by
  have lt : Nat.blt b (2 ^ w.bits) = true ↔ b < 2 ^ w.bits := by simp [Nat.blt_eq]
  unfold canonical isNaN
  cases h : unpack w b <;> simp [lt]

theorem canonical_signed {w : Width} {n m} (h : m < w.inf) : canonical w (signed w n m) = true := by
  have lt := Nat.lt_trans h (inf_lt w)
  refine canonical_iff.mpr ⟨signed_lt lt, fun e => ?_⟩
  rw [unpack_signed lt, magnitude_fin h] at e
  unfold finite at e
  split at e <;> cases e

theorem canonical_nan {w : Width} : canonical w w.nan = true := by cases w <;> decide +kernel

theorem canonical_inf {w : Width} {n} : canonical w (w.big n) = true := by
  cases w <;> cases n <;> decide +kernel

theorem unpack_valid {w : Width} {b} (h : b < 2 ^ w.bits) : Valid w (unpack w b) := by
  obtain ⟨n, m, lt, rfl⟩ := split_sign h
  rw [unpack_signed lt]
  rcases magnitude_cases w m with h | ⟨rfl, c⟩ | ⟨h, j⟩
  · rw [magnitude_fin h]; exact (finite_valid h).1
  · rw [magnitude_inf c]; exact c
  · rw [magnitude_nan h j]; trivial

theorem canonical_pack {w : Width} {x : Num} (h : Valid w x) : canonical w (pack w x) = true := by
  cases x with
  | nan => exact canonical_nan
  | inf => exact canonical_inf
  | fin => exact canonical_signed (valid_lt h)

/-- Canonical bits and valid numbers are the same thing. -/
theorem pack_unpack {w : Width} {b} (h : canonical w b = true) : pack w (unpack w b) = b := by
  obtain ⟨lt, one⟩ := canonical_iff.mp h
  obtain ⟨n, m, k, rfl⟩ := split_sign lt
  rw [unpack_signed k] at one ⊢
  rcases magnitude_cases w m with h | ⟨rfl, c⟩ | ⟨h, j⟩
  · rw [magnitude_fin h]; exact (finite_valid h).2
  · rw [magnitude_inf c]; exact big_inf c
  · rw [magnitude_nan h j] at one ⊢; exact (one rfl).symm

theorem ofBits_canonical (w : Width) (raw : Nat) : canonical w (ofBits w raw) = true :=
  canonical_pack (unpack_valid (Nat.mod_lt _ (Nat.pow_pos (by decide))))

theorem ofBits_id {w : Width} {b} (h : canonical w b = true) : ofBits w b = b := by
  rw [ofBits, Nat.mod_eq_of_lt (canonical_iff.mp h).1, pack_unpack h]

/-! ## The nearest significand -/

def dist (a b : Nat) : Nat := (a - b) + (b - a)

/-- One division decides between two neighbours, and nothing outside them is nearer. -/
theorem choose_near {num d x : Nat} (hd : 0 < d) (h : x ≤ num / d * d ∨ num / d * d + d ≤ x) :
    let r := 2 * (num % d)
    let s := if Nat.ble r d && (!Nat.beq r d || Nat.beq (num / d % 2) 0) then num / d else num / d + 1
    dist num (s * d) ≤ dist num x ∧ (dist num (s * d) = dist num x → x ≠ s * d → s % 2 = 0) := by
  have parts := Nat.div_add_mod num d
  have small := Nat.mod_lt num hd
  rw [Nat.mul_comm] at parts
  have next : (num / d + 1) * d = num / d * d + d := by rw [Nat.add_mul]; omega
  dsimp only
  split
  · rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq] at c
    simp only [dist]
    omega
  · rename_i c
    simp only [Bool.and_eq_true, Nat.ble_eq, Bool.or_eq_true, Bool.not_eq_true',
      ← Bool.not_eq_true, Nat.beq_eq] at c
    simp only [dist, next]
    omega

/-- The quotient fills the significand, unless the exponent is that of the subnormals. -/
theorem quotient_bounds {w : Width} {num den : Nat} :
    let e := (num / den).log2 - w.frac
    num / (den * 2 ^ e) < 2 * 2 ^ w.frac ∧ (e = 0 ∨ 2 ^ w.frac ≤ num / (den * 2 ^ e)) := by
  dsimp only
  rw [← Nat.div_div_eq_div_mul]
  generalize num / den = q
  have hi : q < 2 ^ (q.log2 + 1) := Nat.lt_log2_self
  constructor
  · rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide)), ← two_frac, ← Nat.pow_add]
    exact Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (by decide) (by omega))
  · by_cases h : q.log2 ≤ w.frac
    · left; omega
    · right
      rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide)), ← Nat.pow_add,
        show w.frac + (q.log2 - w.frac) = q.log2 by omega]
      exact Nat.log2_self_le (fun c => by subst c; simp at h)

theorem nearest_bounds (w : Width) (num den : Nat) :
    (nearest w num den).2 ≤ 2 * 2 ^ w.frac ∧
      ((nearest w num den).1 = 0 ∨ 2 ^ w.frac ≤ (nearest w num den).2) := by
  have := quotient_bounds (w := w) (num := num) (den := den)
  simp only [nearest] at this ⊢
  split <;> omega

/-- roundTiesToEven: nothing with a significand of the width is nearer, whatever its exponent, and
the result is even if something else is as near. -/
theorem nearest_spec {w : Width} {num den : Nat} (hd : 0 < den) {f t : Nat} (ht : t < 2 * 2 ^ w.frac) :
    let (e, s) := nearest w num den
    dist num (s * 2 ^ e * den) ≤ dist num (t * 2 ^ f * den) ∧
      (dist num (s * 2 ^ e * den) = dist num (t * 2 ^ f * den) →
        t * 2 ^ f * den ≠ s * 2 ^ e * den → s % 2 = 0) := by
  obtain ⟨_, fills⟩ := quotient_bounds (w := w) (num := num) (den := den)
  simp only [nearest]
  revert fills
  generalize (num / den).log2 - w.frac = e
  intro fills
  have hp : 0 < den * 2 ^ e := Nat.mul_pos hd (Nat.pow_pos (by decide))
  have swap : ∀ s, s * 2 ^ e * den = s * (den * 2 ^ e) := fun s => by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ e)]
  rw [swap]
  refine choose_near hp ?_
  by_cases h : e ≤ f
  · obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le h
    have : t * 2 ^ (e + g) * den = t * 2 ^ g * (den * 2 ^ e) := by
      rw [Nat.pow_add]; simp only [Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm]
    rw [this]
    rcases Nat.lt_or_ge (num / (den * 2 ^ e)) (t * 2 ^ g) with c | c
    · right
      have := Nat.mul_le_mul_right (den * 2 ^ e) c
      rwa [Nat.succ_mul] at this
    · exact .inl (Nat.mul_le_mul_right _ c)
  · left
    have fills := fills.resolve_left (by omega)
    obtain ⟨g, rfl⟩ : ∃ g, e = g + 1 := ⟨e - 1, by omega⟩
    have a : t * 2 ^ f ≤ 2 ^ w.frac * 2 ^ (g + 1) := by
      refine Nat.le_trans (Nat.mul_le_mul (Nat.le_of_lt ht)
        (Nat.pow_le_pow_right (n := 2) (by decide) (show f ≤ g by omega))) (Nat.le_of_eq ?_)
      rw [Nat.pow_succ]; ac_rfl
    calc t * 2 ^ f * den ≤ 2 ^ w.frac * 2 ^ (g + 1) * den := Nat.mul_le_mul_right _ a
      _ = 2 ^ w.frac * (den * 2 ^ (g + 1)) := by rw [Nat.mul_assoc, Nat.mul_comm den]
      _ ≤ _ := Nat.mul_le_mul_right _ fills

/-! ## Overflow, and what the result says -/

/-- The magnitude of a result, before overflow. -/
def rounded (w : Width) (num den : Nat) : Nat :=
  (nearest w num den).2 * 2 ^ (nearest w num den).1

theorem over_pair {w : Width} {e s : Nat} (hi : s ≤ 2 * 2 ^ w.frac) (lo : e = 0 ∨ 2 ^ w.frac ≤ s) :
    w.inf ≤ e * 2 ^ w.frac + s ↔ w.limit ≤ s * 2 ^ e := by
  obtain ⟨more, less⟩ := over_bounds w
  have two : 0 < 2 ^ w.top := Nat.pow_pos (by decide)
  rw [inf_eq, Width.limit]
  rcases Nat.lt_trichotomy e w.top with h | rfl | h
  · have a := Nat.mul_le_mul_right (2 ^ w.frac) h
    rw [Nat.succ_mul] at a
    have b := Nat.mul_le_mul hi (Nat.pow_le_pow_right (n := 2) (by decide) (show e ≤ w.top - 1 by omega))
    have c : 2 * 2 ^ w.frac * 2 ^ (w.top - 1) = 2 ^ w.frac * 2 ^ w.top := by
      rw [show w.top = w.top - 1 + 1 by omega, Nat.pow_succ, Nat.add_sub_cancel]; ac_rfl
    have d := Nat.mul_lt_mul_of_pos_right more two
    constructor <;> intro <;> omega
  · rw [Nat.mul_le_mul_right_iff two]; omega
  · have lo := lo.resolve_left (by omega)
    have a := Nat.mul_le_mul_right (2 ^ w.frac) h
    rw [Nat.succ_mul] at a
    have b := Nat.mul_le_mul lo (Nat.pow_le_pow_right (n := 2) (by decide) h)
    rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_right_comm, Nat.mul_comm (2 ^ w.frac)] at b
    have d := Nat.mul_le_mul_right (2 ^ w.top) less
    constructor <;> intro <;> omega

/-- A result overflows exactly if it would need a larger exponent than the width has, or in `f8` a
larger significand than its highest exponent has. -/
theorem over_iff {w : Width} {num den : Nat} :
    w.inf ≤ (nearest w num den).1 * 2 ^ w.frac + (nearest w num den).2 ↔ w.limit ≤ rounded w num den :=
  over_pair (nearest_bounds w num den).1 (nearest_bounds w num den).2

theorem clip_low {w : Width} {n : Bool} {m : Nat} (h : m < w.inf) : clip w n m = signed w n m := by
  rw [clip, ite_eq_left (Nat.blt_eq.mpr h)]

theorem clip_canonical (w : Width) (n : Bool) (m : Nat) : canonical w (clip w n m) = true := by
  unfold clip
  split
  · exact canonical_signed (Nat.blt_eq.mp ‹_›)
  · exact canonical_inf

/-- A significand and an exponent within range are packed without a change of their value. -/
theorem pack_fits {w : Width} {n : Bool} {e s : Nat} (hi : s ≤ 2 * 2 ^ w.frac) (lo : e = 0 ∨ 2 ^ w.frac ≤ s)
    (h : s * 2 ^ e < w.limit) :
    ∃ f t, unpack w (clip w n (e * 2 ^ w.frac + s)) = .fin n f t ∧ t * 2 ^ f = s * 2 ^ e := by
  have lt := Nat.lt_of_not_le (fun c => Nat.not_le_of_lt h ((over_pair hi lo).mp c))
  have pos := pow_frac_pos w
  rw [clip_low lt, unpack_signed (Nat.lt_trans lt (inf_lt w)), magnitude_fin lt]
  by_cases c : s < 2 ^ w.frac
  · obtain rfl : e = 0 := by omega
    exact ⟨0, s, by simpa using finite_low c, rfl⟩
  · by_cases d : s = 2 * 2 ^ w.frac
    · refine ⟨e + 1, 2 ^ w.frac, ?_, ?_⟩
      · rw [d, show e * 2 ^ w.frac + 2 * 2 ^ w.frac = (e + 1) * 2 ^ w.frac + 2 ^ w.frac by
          rw [Nat.add_mul]; omega]
        exact finite_high (Nat.le_refl _) (by omega)
      · rw [d, Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_left_comm, Nat.mul_assoc]
    · exact ⟨e, s, finite_high (by omega) (by omega), rfl⟩

/-- A result within range has the sign it is given and the nearest magnitude. -/
theorem round_fits {w : Width} {n : Bool} {num den : Nat} (h : rounded w num den < w.limit) :
    ∃ e s, unpack w (round w n num den) = .fin n e s ∧ s * 2 ^ e = rounded w num den :=
  pack_fits (nearest_bounds w num den).1 (nearest_bounds w num den).2 h

/-- A result out of range is the infinity of its sign, or in `f8` the NaN that has none. -/
theorem round_over {w : Width} {n : Bool} {num den : Nat} (h : w.limit ≤ rounded w num den) :
    round w n num den = w.big n := by
  have := Nat.not_lt_of_le (over_iff.mpr h)
  exact ite_eq_right (fun c => this (Nat.blt_eq.mp c))

theorem round_canonical (w : Width) (n : Bool) (num den : Nat) :
    canonical w (round w n num den) = true := clip_canonical ..

/-- What a width holds exactly is not changed. -/
theorem rounded_exact {w : Width} {den f t : Nat} (hd : 0 < den) (ht : t ≤ 2 * 2 ^ w.frac) :
    rounded w (t * 2 ^ f * den) den = t * 2 ^ f := by
  have main : ∀ {f t}, t < 2 * 2 ^ w.frac → rounded w (t * 2 ^ f * den) den = t * 2 ^ f := by
    intro f t ht
    have := (nearest_spec (w := w) (num := t * 2 ^ f * den) hd (f := f) ht).1
    refine Nat.eq_of_mul_eq_mul_right hd ?_
    change dist _ (rounded w _ den * den) ≤ _ at this
    simp only [dist] at this
    omega
  rcases Nat.lt_or_eq_of_le ht with h | rfl
  · exact main h
  · have pos := pow_frac_pos w
    have := main (f := f + 1) (t := 2 ^ w.frac) (by omega)
    rwa [Nat.pow_succ, Nat.mul_comm _ 2, Nat.mul_left_comm, ← Nat.mul_assoc] at this

theorem round_exact {w : Width} {n : Bool} {x den f t : Nat} (hd : 0 < den) (hx : x = t * 2 ^ f)
    (ht : t ≤ 2 * 2 ^ w.frac) (lt : x < w.limit) :
    ∃ e s, unpack w (round w n (x * den) den) = .fin n e s ∧ s * 2 ^ e = x := by
  have := rounded_exact (w := w) (f := f) hd ht
  rw [← hx] at this
  have := round_fits (n := n) (this ▸ lt)
  rwa [‹rounded _ _ _ = _›] at this

/-- Only the ratio matters. -/
theorem round_scale {w : Width} {n : Bool} {num den k : Nat} (hk : 0 < k) :
    round w n (num * k) (den * k) = round w n num den := by
  have : nearest w (num * k) (den * k) = nearest w num den := by
    simp only [nearest, Nat.mul_div_mul_right _ _ hk]
    generalize (num / den).log2 - w.frac = e
    rw [Nat.mul_right_comm den k, Nat.mul_div_mul_right _ _ hk, Nat.mul_mod_mul_right,
      ← Nat.mul_assoc 2]
    have a : ∀ x y, Nat.ble (x * k) (y * k) = Nat.ble x y := fun x y => by
      rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq, Nat.mul_le_mul_right_iff hk]
    have b : ∀ x y, Nat.beq (x * k) (y * k) = Nat.beq x y := fun x y => by
      rw [Bool.eq_iff_iff, Nat.beq_eq, Nat.beq_eq, Nat.mul_left_inj (by omega)]
    rw [a, b]
  simp only [round, this]

end F0.V11.Ieee
