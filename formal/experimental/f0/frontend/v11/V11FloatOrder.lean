import V11FloatCodec

/-!
# The order of values that hold floats

`total_cmp`: the order of `toV` is `FloatVal::total_cmp`, which Rust computes on 64-bit words.
`cmp_toV`: so `V.cmp` is the order of the engine (`spock_engine/src/order.rs`) on values with floats
at any depth, and with it sets, map keys and `choose`.
-/

namespace F0.V11.Ieee

/-! ## The word that Rust compares -/

/-- `shifted ^ (((shifted >> 63) as u64) >> 1) as i64`, with the float at the top of the word. -/
def word (w : Width) (b : Nat) : BitVec 64 :=
  let x := BitVec.ofNat 64 b <<< (64 - w.bits)
  x ^^^ (x.sshiftRight 63 >>> 1)

/-- `FloatVal::total_cmp` of two floats of one width. -/
def totalCmp (w : Width) (a b : Nat) : Ordering := icmp (word w a).toInt (word w b).toInt

theorem flip_pos (x : BitVec 64) (h : x.toNat < 2 ^ 63) : (x ^^^ (x.sshiftRight 63 >>> 1)).toInt = x.toNat := by
  have m : x.msb = false := by rw [BitVec.msb_eq_decide]; simp; omega
  have z : x.sshiftRight 63 = 0#64 := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.sshiftRight_eq_of_msb_false m, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    simp; omega
  rw [z]
  simp [BitVec.toInt_eq_msb_cond, m]

/-- Flipping the 63 low bits of a negative word. -/
theorem flip_neg (x : BitVec 64) (h : 2 ^ 63 ≤ x.toNat) :
    (x ^^^ (x.sshiftRight 63 >>> 1)).toInt = .negSucc (x.toNat - 2 ^ 63) := by
  have lt := x.isLt
  have m : x.msb = true := by rw [BitVec.msb_eq_decide]; simp; omega
  have z : x.sshiftRight 63 >>> 1 = BitVec.ofNat 64 (2 ^ 63 - 1) := by
    have : ~~~x >>> 63 = 0#64 := by
      apply BitVec.eq_of_toNat_eq
      rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_not]
      simp; omega
    rw [BitVec.sshiftRight_eq_of_msb_true m, this]
    decide
  have r : (x ^^^ BitVec.ofNat 64 (2 ^ 63 - 1)).toNat = 2 ^ 64 - (x.toNat - 2 ^ 63 + 1) := by
    obtain ⟨l, e⟩ := Nat.exists_eq_add_of_le h
    have low : l < 2 ^ 63 := by omega
    rw [BitVec.toNat_xor, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide), e, Nat.add_sub_cancel_left]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ (by omega)]
    rcases Nat.lt_trichotomy i 63 with c | rfl | c
    · rw [Nat.testBit_two_pow_add_gt c]
      simp [c, show i < 64 by omega]
    · rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow low]
      simp
    · have a : (2 ^ 63 + l).testBit i = false := Nat.testBit_lt_two_pow
        (Nat.lt_of_lt_of_le (show _ < 2 ^ 64 by omega) (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [a, show ¬ i < 63 by omega, show ¬ i < 64 by omega]
  rw [z, BitVec.toInt_eq_toNat_cond, r]
  split <;> omega

/-- Rust's word is the key, scaled: `b * 2^k`, and `-1 - m * 2^k` for a negative float. -/
theorem word_key {w : Width} {b : Nat} (h : b < 2 ^ w.bits) : (word w b).toInt =
    match key w b with
    | .ofNat m => .ofNat (m * 2 ^ (64 - w.bits))
    | .negSucc m => .negSucc (m * 2 ^ (64 - w.bits)) := by
  have pos : 0 < 2 ^ (64 - w.bits) := Nat.pow_pos (by decide)
  have full : 2 ^ 64 = 2 ^ w.bits * 2 ^ (64 - w.bits) := by cases w <;> decide
  have half : 2 ^ 63 = w.sign * 2 ^ (64 - w.bits) := by cases w <;> decide
  have lt : b * 2 ^ (64 - w.bits) < 2 ^ 64 := by rw [full]; exact Nat.mul_lt_mul_of_pos_right h pos
  have small : b < 2 ^ 64 := Nat.lt_of_le_of_lt (Nat.le_mul_of_pos_right _ pos) lt
  have x : (BitVec.ofNat 64 b <<< (64 - w.bits)).toNat = b * 2 ^ (64 - w.bits) := by
    rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt small, Nat.shiftLeft_eq, Nat.mod_eq_of_lt lt]
  unfold word key
  by_cases c : w.sign ≤ b
  · rw [ite_eq_left (Nat.ble_eq.mpr c)]
    dsimp only
    rw [flip_neg _ (by rw [x, half]; exact Nat.mul_le_mul_right _ c), x, half, ← Nat.sub_mul]
  · rw [ite_eq_right (fun k => c (Nat.ble_eq.mp k))]
    dsimp only
    rw [flip_pos _ (by rw [x, half]; exact Nat.mul_lt_mul_of_pos_right (by omega) pos), x]
    rfl

theorem ncmp_scale {a b k : Nat} (h : 0 < k) : ncmp (a * k) (b * k) = ncmp a b := by
  cases e : ncmp a b
  · exact ncmp_lt.mpr (Nat.mul_lt_mul_of_pos_right (ncmp_lt.mp e) h)
  · rw [ncmp_eq.mp e]; exact ncmp_eq.mpr rfl
  · rw [← ncmp_swap] at e ⊢
    have : ncmp b a = .lt := by cases c : ncmp b a <;> rw [c] at e <;> first | rfl | cases e
    rw [ncmp_lt.mpr (Nat.mul_lt_mul_of_pos_right (ncmp_lt.mp this) h)]; rfl

/-- The order of the values `toV` is the order that Rust gives to the bits. -/
theorem total_cmp {w : Width} {a b : Nat} (ha : a < 2 ^ w.bits) (hb : b < 2 ^ w.bits) :
    V.cmp (toV w a) (toV w b) = totalCmp w a b := by
  have pos : 0 < 2 ^ (64 - w.bits) := Nat.pow_pos (by decide)
  rw [toV_cmp, totalCmp, word_key ha, word_key hb]
  cases key w a <;> cases key w b <;> simp only [icmp, ncmp_scale pos]

/-! ## Values of the engine -/

/-- A value with its floats told apart from its integers, as the engine's words are. A struct or a
tuple is constructor 0, and a map is the list of its pairs. -/
inductive E where
  | bool (b : Bool)
  | int (z : Int)
  | float (w : Width) (b : Nat)
  | con (tag : Nat) (args : List E)
  | list (elems : List E)

mutual
/-- How the value is stored here. -/
def E.toV : E → V
  | .bool b => .bool b
  | .int z => .int z
  | .float w b => Ieee.toV w b
  | .con i as => .con i (allToV as)
  | .list as => .list (allToV as)
def allToV : List E → List V
  | [] => []
  | a :: as => a.toV :: allToV as
end

mutual
/-- `order.rs`: a constructor's index and then its fields, a collection's length and then its
elements, floats by `total_cmp`. Values of two types are never compared. -/
def E.cmp : E → E → Ordering
  | .bool a, .bool b => bcmp a b
  | .int a, .int b => icmp a b
  | .float w a, .float _ b => totalCmp w a b
  | .con i as, .con j bs => (ncmp i j).then (allCmp as bs)
  | .list as, .list bs => (ncmp as.length bs.length).then (allCmp as bs)
  | _, _ => .eq
def allCmp : List E → List E → Ordering
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs => (E.cmp a b).then (allCmp as bs)
end

mutual
/-- Two values that can have one type, with the bits of their floats in range. -/
def E.Alike : E → E → Prop
  | .bool _, .bool _ | .int _, .int _ => True
  | .float v a, .float w b => v = w ∧ a < 2 ^ v.bits ∧ b < 2 ^ w.bits
  | .con i as, .con j bs => i = j → AllAlike as bs
  | .list as, .list bs => AllAlike as bs
  | _, _ => False
def AllAlike : List E → List E → Prop
  | a :: as, b :: bs => E.Alike a b ∧ AllAlike as bs
  | _, _ => True
end

theorem allToV_length : ∀ as, (allToV as).length = as.length
  | [] => rfl
  | _ :: as => by simp [allToV, allToV_length as]

mutual
/-- The order of the stored values is that of the engine, whatever holds the floats. -/
theorem cmp_toV : ∀ {a b : E}, E.Alike a b → V.cmp a.toV b.toV = E.cmp a b
  | .bool _, b, h => by cases b <;> simp only [E.Alike] at h; simp only [E.toV, V.cmp, E.cmp]
  | .int _, b, h => by cases b <;> simp only [E.Alike] at h; simp only [E.toV, V.cmp, E.cmp]
  | .float _ _, b, h => by
    cases b <;> simp only [E.Alike] at h
    obtain ⟨rfl, ha, hb⟩ := h
    simp only [E.toV, E.cmp, total_cmp ha hb]
  | .con i as, b, h => by
    cases b <;> simp only [E.Alike] at h
    rename_i j bs
    simp only [E.toV, V.cmp, E.cmp]
    cases c : ncmp i j <;> simp only [Ordering.then]
    exact allCmp_toV (h (ncmp_eq.mp c))
  | .list as, b, h => by
    cases b <;> simp only [E.Alike] at h
    simp only [E.toV, V.cmp, E.cmp, allToV_length, allCmp_toV h]
theorem allCmp_toV : ∀ {as bs : List E}, AllAlike as bs → cmpAll (allToV as) (allToV bs) = allCmp as bs
  | [], bs, _ => by cases bs <;> simp only [allToV, cmpAll, allCmp]
  | a :: as, bs, h => by
    cases bs with
    | nil => simp only [allToV, cmpAll, allCmp]
    | cons b bs =>
      simp only [AllAlike] at h
      simp only [allToV, cmpAll, allCmp, cmp_toV h.1, allCmp_toV h.2]
end

/-- So the engine finds two values equal exactly if they are stored as one value. An ascending list
here is a sorted set or map there. -/
theorem same_toV {a b : E} (h : E.Alike a b) : a.toV = b.toV ↔ E.cmp a b = .eq := by
  rw [← cmp_toV h, cmp_eq]

end F0.V11.Ieee
