import V11FloatWider

/-!
# Decimal literals

The text is that of the lexer (`spock_syntax/src/lexer.rs`), which has no sign: `-0.1` is a negation.
A literal is rounded once, at its own width, from its exact value. `literal_exact` says that the
shortcuts for very large and very small exponents change nothing.

Where a `Rational` is expected, the same text means its exact value. `V11Elab.decimal` reads it, and
nothing here replaces that.
-/

namespace F0.V11.Ieee

inductive Suffix where | none | of (w : Width)
  deriving DecidableEq, Repr

/-- `digits * 10 ^ exp`, exactly. -/
structure Decimal where
  digits : Nat
  exp : Int
  suffix : Suffix
  deriving DecidableEq, Repr

/-- The value after more digits, how many there were, and what follows. An underscore is skipped. -/
def moreDigits : List Char → Nat → Nat → Nat × Nat × List Char
  | [], n, k => (n, k, [])
  | c :: cs, n, k =>
    if c == '_' then moreDigits cs n k
    else if c.isDigit then moreDigits cs (10 * n + (c.toNat - 48)) (k + 1) else (n, k, c :: cs)

/-- Digits, of which the first is not an underscore. -/
def someDigits (cs : List Char) (n : Nat) : Option (Nat × Nat × List Char) :=
  match cs with
  | c :: _ => if c.isDigit then some (moreDigits cs n 0) else none
  | [] => none

def suffixOf : List Char → Option Suffix
  | [] => some .none
  | ['f', '8'] => some (.of .f8)
  | ['f', '1', '6'] => some (.of .f16)
  | ['f', '3', '2'] => some (.of .f32)
  | ['f', '6', '4'] => some (.of .f64)
  | _ => none

/-- An exponent if there is one, and the rest. -/
def exponent : List Char → Option (Option Int × List Char)
  | c :: cs =>
    if c == 'e' || c == 'E' then
      let (neg, cs) := match cs with | '-' :: cs => (true, cs) | '+' :: cs => (false, cs) | _ => (false, cs)
      (someDigits cs 0).map fun (n, _, rest) => (some (if neg then -Int.ofNat n else Int.ofNat n), rest)
    else some (none, c :: cs)
  | [] => some (none, [])

/-- `none` is what the lexer does not read as a float. Digits alone are an integer. -/
def parse (raw : String) : Option Decimal := do
  let (n, _, rest) ← someDigits raw.toList 0
  let (n, places, rest) ← match rest with
    | '.' :: cs => someDigits cs n
    | _ => some (n, 0, rest)
  let (e, rest) ← exponent rest
  let suffix ← suffixOf rest
  if Nat.beq places 0 && e.isNone && suffix = .none then none
  else some ⟨n, e.getD 0 - Int.ofNat places, suffix⟩

/-- The exact value, rounded once. -/
def Decimal.exact (w : Width) (d : Decimal) : Nat :=
  round w false (d.digits * 10 ^ d.exp.toNat * 2 ^ w.unit) (10 ^ (-d.exp).toNat)

/-- The same without powers that no result depends on, since an exponent can be any number. -/
def Decimal.float (w : Width) (d : Decimal) : Nat :=
  if Nat.beq d.digits 0 then 0 else match d.exp with
  | .ofNat k => if Nat.ble (2 ^ w.expo) k then w.big false else round w false (d.digits * 10 ^ k * 2 ^ w.unit) 1
  | .negSucc k => if Nat.ble (d.digits.log2 + w.unit + 1) k then 0
    else round w false (d.digits * 2 ^ w.unit) (10 ^ (k + 1))

theorem round_large {w : Width} {num : Nat} (h : 2 ^ (2 ^ w.expo + w.frac) ≤ num) :
    round w false num 1 = w.big false := by
  have log : 2 ^ w.expo + w.frac ≤ num.log2 :=
    (Nat.le_log2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.pow_pos (by decide)) h))).mpr h
  have big : w.inf ≤ 2 ^ w.expo * 2 ^ w.frac := by cases w <;> decide
  have : w.inf ≤ (num.log2 - w.frac) * 2 ^ w.frac :=
    Nat.le_trans big (Nat.mul_le_mul_right _ (by omega))
  simp only [round, nearest, clip, Nat.div_one]
  exact ite_eq_right fun c => Nat.not_lt_of_le (Nat.le_trans this (Nat.le_add_right _ _)) (Nat.blt_eq.mp c)

theorem round_small {w : Width} {n : Bool} {num den : Nat} (h : 2 * num < den) :
    round w n num den = signed w n 0 := by
  have a : num / den = 0 := Nat.div_eq_of_lt (by omega)
  have b : num % den = num := Nat.mod_eq_of_lt (by omega)
  have c : Nat.ble (2 * num) den = true := Nat.ble_eq.mpr (by omega)
  have d : Nat.beq (2 * num) den = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; omega
  simp [round, nearest, a, b, c, d, clip_low (inf_pos w)]

theorem float_exact (w : Width) (d : Decimal) : d.float w = d.exact w := by
  obtain ⟨n, e, x⟩ := d
  unfold Decimal.float Decimal.exact
  dsimp only
  by_cases z : n = 0
  · subst z; simp [round_zero, signed]
  have hz : Nat.beq n 0 = false := by rw [← Bool.not_eq_true, Nat.beq_eq]; exact z
  rw [hz]
  simp only [Bool.false_eq_true, ite_false]
  cases e with
  | ofNat k =>
    have a : (Int.ofNat k).toNat = k := rfl
    have b : (-Int.ofNat k).toNat = 0 := by simp
    dsimp only
    rw [a, b, Nat.pow_zero]
    split
    · rename_i h
      have h := Nat.ble_eq.mp h
      refine (round_large ?_).symm
      have p : 2 ^ (2 ^ w.expo) ≤ 10 ^ k := Nat.le_trans (Nat.pow_le_pow_right (by decide) h)
        (Nat.pow_le_pow_left (by decide) k)
      have q : 2 ^ w.frac ≤ 2 ^ w.unit := Nat.pow_le_pow_right (by decide) (by cases w <;> decide)
      rw [Nat.pow_add]
      exact Nat.mul_le_mul (Nat.le_trans p (Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero z))) q
    · rfl
  | negSucc k =>
    have a : (Int.negSucc k).toNat = 0 := rfl
    have b : (-Int.negSucc k).toNat = k + 1 := rfl
    dsimp only
    rw [a, b, Nat.pow_zero, Nat.mul_one]
    split
    · rename_i h
      have h := Nat.ble_eq.mp h
      refine ((round_small (n := false) ?_).trans rfl).symm
      have p : 2 ^ (k + 1) ≤ 10 ^ (k + 1) := Nat.pow_le_pow_left (by decide) _
      have q : n < 2 ^ (n.log2 + 1) := Nat.lt_log2_self
      have r : 2 ^ (n.log2 + 1) * 2 ^ (w.unit + 1) ≤ 2 ^ (k + 1) := by
        rw [← Nat.pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
      have s := Nat.mul_lt_mul_of_pos_right q (Nat.pow_pos (n := w.unit + 1) (by decide : 0 < 2))
      rw [Nat.pow_succ 2 w.unit] at s r
      have t : n * (2 ^ w.unit * 2) = 2 * (n * 2 ^ w.unit) := by ac_rfl
      omega
    · rfl

inductive LiteralError where | syntax
  deriving DecidableEq, Repr

/-- A suffix decides the width, then the expected type, and otherwise it is `f64`. A suffix that is
not the expected type is a type mismatch, for the caller to refuse. -/
def literal (want : Option Width) (raw : String) : Except LiteralError (Width × Nat) :=
  match parse raw with
  | none => .error .syntax
  | some d => match d.suffix with
    | .of w => .ok (w, d.float w)
    | .none => let w := want.getD .f64; .ok (w, d.float w)

/-- A literal is the exact value of its text, rounded once at its width. -/
theorem literal_exact {want raw w b} (h : literal want raw = .ok (w, b)) :
    ∃ d, parse raw = some d ∧ b = d.exact w ∧ canonical w b = true := by
  unfold literal at h
  split at h
  · cases h
  · rename_i d p
    refine ⟨d, p, ?_⟩
    split at h
    all_goals
      cases h
      exact ⟨float_exact .., float_exact _ d ▸ round_canonical ..⟩

/-- A whole decimal is the whole number that `V11Elab.wholeFloat` reads. -/
theorem whole_literal {w : Width} {z k : Nat} {x : Suffix} :
    Decimal.float w ⟨z * 10 ^ (k + 1), Int.negSucc k, x⟩ = whole w (Int.ofNat z) := by
  have a : (Int.negSucc k).toNat = 0 := rfl
  have b : (-Int.negSucc k).toNat = k + 1 := rfl
  rw [float_exact, Decimal.exact]
  dsimp only
  rw [a, b, Nat.pow_zero, Nat.mul_one, Nat.mul_right_comm]
  have := round_scale (w := w) (n := false) (num := z * 2 ^ w.unit) (den := 1) (k := 10 ^ (k + 1))
    (Nat.pow_pos (by decide))
  rw [Nat.one_mul] at this
  rw [this, whole, ofUnits_eq]
  have cast : Int.ofNat z * Int.ofNat (2 ^ w.unit) = Int.ofNat (z * 2 ^ w.unit) := rfl
  rw [cast]
  split
  · rename_i h
    have : z * 2 ^ w.unit = 0 := Int.ofNat.inj h
    rw [this, round_zero]
  · have : decide (Int.ofNat (z * 2 ^ w.unit) < 0) = false :=
      decide_eq_false (Int.not_lt.mpr (Int.natCast_nonneg _))
    rw [this]; rfl

end F0.V11.Ieee
