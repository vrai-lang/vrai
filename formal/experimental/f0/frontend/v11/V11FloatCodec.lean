import V11FloatWider

/-!
# Floats as values, and on the wire

`key` is the order of `FloatVal::total_cmp` as an integer: `-1.0 < -0.0 < +0.0 < 1.0 < inf < NaN`. The
bits themselves are not in that order, since a negative number has the larger bits. `toV` stores the
key, so `V.cmp` is the order of the engine and equality of values is equality of bits.

A float on the wire is `(width, canonical bits)`. `decode` accepts exactly what `encode` writes.
-/

namespace F0.V11.Ieee

/-! ## The total order -/

def key (w : Width) (b : Nat) : Int :=
  if Nat.ble w.sign b then .negSucc (b - w.sign) else .ofNat b

def ofKey (w : Width) : Int → Nat
  | .ofNat m => m
  | .negSucc m => w.sign + m

theorem ofKey_key (w : Width) (b : Nat) : ofKey w (key w b) = b := by
  unfold key
  split
  · rename_i h; have := Nat.ble_eq.mp h; simp only [ofKey]; omega
  · rfl

theorem key_inj {w : Width} {a b : Nat} (h : key w a = key w b) : a = b := by
  rw [← ofKey_key w a, h, ofKey_key]

theorem key_signed {w : Width} {n m} (h : m < w.sign) :
    key w (signed w n m) = if n then .negSucc m else .ofNat m := by
  cases n
  · have : Nat.ble w.sign m = false := by rw [← Bool.not_eq_true, Nat.ble_eq]; omega
    simp [key, signed, this]
  · have : Nat.ble w.sign (w.sign + m) = true := by rw [Nat.ble_eq]; omega
    simp [key, signed, this]

/-- The units of a finite magnitude. -/
def size (w : Width) (m : Nat) : Nat :=
  match m / 2 ^ w.frac with
  | 0 => m % 2 ^ w.frac
  | e + 1 => (2 ^ w.frac + m % 2 ^ w.frac) * 2 ^ e

theorem finite_size (w : Width) (n : Bool) (m : Nat) :
    ∃ e s, finite w n m = .fin n e s ∧ s * 2 ^ e = size w m := by
  unfold finite size
  generalize m / 2 ^ w.frac = q
  cases q
  · exact ⟨_, _, rfl, by simp⟩
  · exact ⟨_, _, rfl, rfl⟩

theorem size_step (w : Width) (m : Nat) : size w m < size w (m + 1) := by
  have pos := pow_frac_pos w
  have small := Nat.mod_lt m pos
  have parts := Nat.div_add_mod m (2 ^ w.frac)
  unfold size
  generalize m / 2 ^ w.frac = q at *
  generalize m % 2 ^ w.frac = r at *
  generalize 2 ^ w.frac = p at *
  subst parts
  by_cases c : r + 1 < p
  · rw [Nat.add_assoc, Nat.mul_add_div pos, Nat.mul_add_mod, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]
    cases q
    · exact Nat.lt_succ_self r
    · exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))
  · have : p * q + r + 1 = p * (q + 1) := by rw [Nat.mul_succ]; omega
    rw [this, Nat.mul_div_cancel_left _ pos, Nat.mul_mod_right]
    cases q with
    | zero => simp; omega
    | succ q =>
      dsimp only
      have : (p + 0) * 2 ^ (q + 1) = (2 * p) * 2 ^ q := by rw [Nat.pow_succ]; simp; ac_rfl
      rw [this]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by decide))

theorem size_lt {w : Width} {m n : Nat} (h : m < n) : size w m < size w n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with c | rfl
    · exact Nat.lt_trans (ih c) (size_step w n)
    · exact size_step w m

theorem lt_of_size {w : Width} {m n : Nat} (h : size w m < size w n) : m < n := by
  rcases Nat.lt_trichotomy m n with c | rfl | c
  · exact c
  · omega
  · have := size_lt (w := w) c; omega

theorem eq_of_size {w : Width} {m n : Nat} (h : size w m = size w n) : m = n := by
  rcases Nat.lt_trichotomy m n with c | rfl | c
  · have := size_lt (w := w) c; omega
  · rfl
  · have := size_lt (w := w) c; omega

theorem size_zero (w : Width) : size w 0 = 0 := by simp [size]

/-- Bits that are no NaN: a sign, a magnitude, and what they say. -/
theorem ordered_cases {w : Width} {a : Nat} (h : a < 2 ^ w.bits) (k : isNaN w a = false) :
    ∃ n m, a = signed w n m ∧ m ≤ w.inf ∧ key w a = (if n then .negSucc m else .ofNat m) ∧
      (m = w.inf ∧ unpack w a = .inf n ∨
        m < w.inf ∧ ∃ e s, unpack w a = .fin n e s ∧ units n e s = if n then -(size w m : Int) else size w m) := by
  obtain ⟨n, m, lt, rfl⟩ := split_sign h
  have u := unpack_signed (n := n) lt
  rcases magnitude_cases w m with c | ⟨rfl, c⟩ | ⟨c, j⟩
  · refine ⟨n, m, rfl, Nat.le_of_lt c, key_signed lt, .inr ⟨c, ?_⟩⟩
    obtain ⟨e, s, f, z⟩ := finite_size w n m
    exact ⟨e, s, by rw [u, magnitude_fin c, f], by rw [← z]; cases n <;> rfl⟩
  · exact ⟨n, _, rfl, Nat.le_refl _, key_signed lt, .inl ⟨rfl, by rw [u, magnitude_inf c]⟩⟩
  · rw [isNaN, u, magnitude_nan c j] at k; cases k

theorem not_nan {w : Width} {a b : Nat} {o} (h : cmp w a b = some o) :
    isNaN w a = false ∧ isNaN w b = false := by
  constructor <;> (rw [← Bool.not_eq_true]; intro c)
  · rw [cmp_none.mpr (.inl c)] at h; cases h
  · rw [cmp_none.mpr (.inr c)] at h; cases h

/-- The total order extends `<`. -/
theorem key_lt {w : Width} {a b : Nat} (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (h : cmp w a b = some .lt) : key w a < key w b := by
  obtain ⟨na, nb⟩ := not_nan h
  obtain ⟨m, i, _, hi, ka, ca⟩ := ordered_cases ha na
  obtain ⟨n, j, _, hj, kb, cb⟩ := ordered_cases hb nb
  rw [ka, kb]
  unfold cmp at h
  rcases ca with ⟨rfl, ca⟩ | ⟨li, e, s, ca, ua⟩ <;> rcases cb with ⟨rfl, cb⟩ | ⟨lj, f, t, cb, ub⟩ <;>
    rw [ca, cb] at h <;> simp only [Num.cmp, Option.some.injEq] at h
  · cases m <;> cases n <;> simp [bcmp] at h ⊢ <;> omega
  · cases m <;> cases n <;> simp at h ⊢ <;> omega
  · cases m <;> cases n <;> simp at h ⊢ <;> omega
  · rw [icmp_lt, ua, ub] at h
    cases m <;> cases n <;> simp at h ⊢
    · exact lt_of_size h
    · omega
    · omega
    · have := lt_of_size h; omega

/-- It separates only the two zeros. -/
theorem key_eq {w : Width} {a b : Nat} (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits)
    (h : cmp w a b = some .eq) : a = b ∨ isZero w a = true ∧ isZero w b = true := by
  obtain ⟨na, nb⟩ := not_nan h
  obtain ⟨m, i, ea, hi, _, ca⟩ := ordered_cases ha na
  obtain ⟨n, j, eb, hj, _, cb⟩ := ordered_cases hb nb
  unfold cmp at h
  have zero : ∀ {n e s}, units n e s = 0 → s = 0 := by
    intro n e s h
    have p := units_natAbs (n := n) (e := e) (s := s)
    rw [h] at p
    simpa [Nat.mul_eq_zero] using p.symm
  rcases ca with ⟨rfl, ca⟩ | ⟨li, e, s, ca, ua⟩ <;> rcases cb with ⟨rfl, cb⟩ | ⟨lj, f, t, cb, ub⟩ <;>
    rw [ca, cb] at h <;> simp only [Num.cmp, Option.some.injEq] at h
  · left; rw [ea, eb]; cases m <;> cases n <;> simp [bcmp] at h ⊢
  · cases m <;> simp at h
  · cases n <;> simp at h
  · rw [icmp_eq] at h
    by_cases c : m = n
    · subst c
      left
      rw [ua, ub] at h
      rw [ea, eb, eq_of_size (w := w) (m := i) (n := j) (by cases m <;> simp at h <;> omega)]
    · right
      have z : units m e s = 0 ∧ units n f t = 0 := by
        rw [ua, ub] at h ⊢
        cases m <;> cases n <;> simp at h c ⊢ <;> omega
      simp [isZero, ca, cb, zero z.1, zero z.2]

theorem key_zeros (w : Width) : key w (signed w true 0) < key w 0 := by cases w <;> decide +kernel

/-- NaN is above everything. -/
theorem key_nan {w : Width} {a : Nat} (h : canonical w a = true) (k : a ≠ w.nan) : key w a < key w w.nan := by
  obtain ⟨lt, one⟩ := canonical_iff.mp h
  have na : isNaN w a = false := by
    unfold isNaN; split
    · rename_i e; exact absurd (one e) k
    · rfl
  obtain ⟨n, m, _, hm, ka, c⟩ := ordered_cases lt na
  have kn := key_signed (w := w) (n := false) (nan_lt w)
  simp only [signed, Bool.false_eq_true, ite_false] at kn
  have below : m < w.nan := by
    have g := nan_ge w
    rcases c with ⟨rfl, c⟩ | ⟨c, _⟩
    · have v := unpack_valid lt
      rw [c] at v
      exact g.2 v
    · omega
  rw [ka, kn]
  cases n <;> simp <;> omega

/-! ## Values -/

def toV (w : Width) (b : Nat) : V := .int (key w b)

/-- The bits of a value of a width, if it is one. -/
def ofV (w : Width) : V → Option Nat
  | .int z => let b := ofKey w z
    if canonical w b && (toV w b).same (.int z) then some b else none
  | _ => none

theorem ofV_toV {w : Width} {b : Nat} (h : canonical w b = true) : ofV w (toV w b) = some b := by
  simp [ofV, toV, ofKey_key, h, same_iff]

theorem toV_ofV {w : Width} {v : V} {b : Nat} (h : ofV w v = some b) :
    v = toV w b ∧ canonical w b = true := by
  unfold ofV at h
  split at h
  · rename_i z
    dsimp only at h
    split at h
    · rename_i c
      cases h
      rw [Bool.and_eq_true] at c
      exact ⟨(same_iff.mp c.2).symm, c.1⟩
    · cases h
  · cases h

/-- Two floats are the same value only if they are the same bits. So `-0.0` and `+0.0` are two states,
and NaN is one. This is not `eq`. -/
theorem toV_inj {w : Width} {a b : Nat} (h : toV w a = toV w b) : a = b := key_inj (V.int.inj h)

theorem toV_cmp (w : Width) (a b : Nat) : V.cmp (toV w a) (toV w b) = icmp (key w a) (key w b) := by
  simp [toV, V.cmp]

/-! ## The wire -/

structure Wire where
  width : Nat
  bits : Nat
  deriving DecidableEq, Repr

inductive WireError where
  /-- Not the width of the declared type. -/
  | width
  /-- More bits than the width has. -/
  | range
  /-- A NaN with another sign or payload. -/
  | nan
  deriving DecidableEq, Repr

def encode (w : Width) (b : Nat) : Wire := ⟨w.bits, b⟩

def decode (w : Width) (x : Wire) : Except WireError Nat :=
  if !Nat.beq x.width w.bits then .error .width
  else if !Nat.blt x.bits (2 ^ w.bits) then .error .range
  else if isNaN w x.bits && !Nat.beq x.bits w.nan then .error .nan
  else .ok x.bits

theorem decode_iff {w : Width} {x : Wire} {b : Nat} :
    decode w x = .ok b ↔ x = encode w b ∧ canonical w b = true := by
  obtain ⟨v, y⟩ := x
  simp only [decode, encode, canonical, Wire.mk.injEq]
  by_cases p : v = w.bits
  · by_cases q : Nat.blt y (2 ^ w.bits) = true
    · by_cases r : (isNaN w y && !Nat.beq y w.nan) = true
      · simp only [p, q, r, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false, ite_true,
          reduceCtorEq, false_iff, true_and]
        rintro ⟨rfl, c⟩
        cases m : isNaN w y <;> cases n : Nat.beq y w.nan <;> simp_all
      · have r' : (!isNaN w y || Nat.beq y w.nan) = true := by
          cases m : isNaN w y <;> cases n : Nat.beq y w.nan <;> simp_all
        simp only [p, q, r, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false,
          Except.ok.injEq, true_and]
        constructor
        · rintro rfl; exact ⟨rfl, by rw [q, r']; rfl⟩
        · exact fun h => h.1
    · simp only [p, q, Nat.beq_refl, Bool.not_true, Bool.not_false, Bool.false_eq_true, ite_false,
        ite_true, reduceCtorEq, false_iff, true_and]
      rintro ⟨rfl, c⟩
      simp [q] at c
  · have : Nat.beq v w.bits = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact p
    simp [this, p]

/-- Every canonical float survives the wire, the sign of a zero included. -/
theorem decode_encode {w : Width} {b : Nat} (h : canonical w b = true) :
    decode w (encode w b) = .ok b := decode_iff.mpr ⟨rfl, h⟩

/-- Two different wires never give one float, so altered bits are another float or an error. -/
theorem decode_inj {w : Width} {x y : Wire} {b : Nat} (hx : decode w x = .ok b)
    (hy : decode w y = .ok b) : x = y := by
  rw [(decode_iff.mp hx).1, (decode_iff.mp hy).1]

/-- No wire is a float of two widths. -/
theorem decode_width {v w : Width} {x : Wire} {a b : Nat} (hv : decode v x = .ok a)
    (hw : decode w x = .ok b) : v = w := by
  have h : v.bits = w.bits :=
    congrArg Wire.width ((decode_iff.mp hv).1.symm.trans (decode_iff.mp hw).1)
  cases v <;> cases w <;> first | rfl | (simp [Width.bits] at h)

end F0.V11.Ieee
