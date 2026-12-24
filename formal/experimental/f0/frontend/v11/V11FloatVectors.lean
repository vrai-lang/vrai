import V11FloatLiteral
import V11FloatCodec
import V11Core

/-!
# Test vectors, evaluated by the kernel

Every table is data, so `controls/float` can also give it to Rust. The bits are written out and not
calculated from anything here.
-/

namespace F0.V11.Ieee

structure Row where
  op : Op
  width : Width
  args : List Nat
  want : Out

def Row.holds (r : Row) : Bool := decide (eval r.width r.op r.args = r.want)

private def bin (o : Op) (w : Width) (a b c : Nat) : Row := ⟨o, w, [a, b], .float c⟩
private def una (o : Op) (w : Width) (a c : Nat) : Row := ⟨o, w, [a], .float c⟩
private def is (o : Op) (w : Width) (as : List Nat) (c : Bool) : Row := ⟨o, w, as, .bool c⟩

/-! ## Rounding -/

/-- Exact ties. The significand is even below in the first of each pair and odd in the second. -/
def ties : List Row := [
  bin .add .f16 0x3C00 0x1000 0x3C00,  -- 1 + 2^-11
  bin .add .f16 0x3C01 0x1000 0x3C02,
  bin .add .f32 0x3F800000 0x33800000 0x3F800000,  -- 1 + 2^-24
  bin .add .f32 0x3F800001 0x33800000 0x3F800002,
  bin .add .f64 0x3FF0000000000000 0x3CA0000000000000 0x3FF0000000000000,  -- 1 + 2^-53
  bin .add .f64 0x3FF0000000000001 0x3CA0000000000000 0x3FF0000000000002,
  -- The same below zero.
  bin .sub .f16 0xBC00 0x1000 0xBC00,
  bin .sub .f16 0xBC01 0x1000 0xBC02,
  bin .sub .f32 0xBF800000 0x33800000 0xBF800000,
  bin .sub .f32 0xBF800001 0x33800000 0xBF800002,
  bin .sub .f64 0xBFF0000000000000 0x3CA0000000000000 0xBFF0000000000000,
  bin .sub .f64 0xBFF0000000000001 0x3CA0000000000000 0xBFF0000000000002,
  -- One unit more than half is no tie.
  bin .add .f16 0x3C00 0x1001 0x3C01,
  bin .add .f32 0x3F800000 0x33800001 0x3F800001,
  bin .add .f64 0x3FF0000000000000 0x3CA0000000000001 0x3FF0000000000001,
  -- (1 + ulp) * 1.5, a product that is a tie.
  bin .mul .f16 0x3C01 0x3E00 0x3E02,
  bin .mul .f32 0x3F800001 0x3FC00000 0x3FC00002,
  bin .mul .f64 0x3FF0000000000001 0x3FF8000000000000 0x3FF8000000000002,
  bin .mul .f16 0x3C03 0x3E00 0x3E04,
  bin .mul .f32 0x3F800003 0x3FC00000 0x3FC00004,
  bin .mul .f64 0x3FF0000000000003 0x3FF8000000000000 0x3FF8000000000004]

/-- The significand rounds up to a power of two. -/
def carries : List Row := [
  bin .add .f16 0x3FFF 0x1000 0x4000,
  bin .add .f32 0x3FFFFFFF 0x33800000 0x40000000,
  bin .add .f64 0x3FFFFFFFFFFFFFFF 0x3CA0000000000000 0x4000000000000000]

def subnormals : List Row := [
  -- Smallest times a half: a tie between 0 and 1, and then between 1 and 2.
  bin .mul .f16 0x0001 0x3800 0x0000,
  bin .mul .f32 0x00000001 0x3F000000 0x00000000,
  bin .mul .f64 0x0000000000000001 0x3FE0000000000000 0x0000000000000000,
  bin .mul .f16 0x0003 0x3800 0x0002,
  bin .mul .f32 0x00000003 0x3F000000 0x00000002,
  bin .mul .f64 0x0000000000000003 0x3FE0000000000000 0x0000000000000002,
  -- Just above a half does not underflow.
  bin .mul .f16 0x0001 0x3801 0x0001,
  bin .mul .f32 0x00000001 0x3F000001 0x00000001,
  bin .mul .f64 0x0000000000000001 0x3FE0000000000001 0x0000000000000001,
  -- Underflow keeps the sign.
  bin .mul .f16 0x8001 0x3800 0x8000,
  bin .mul .f32 0x80000001 0x3F000000 0x80000000,
  bin .mul .f64 0x8000000000000001 0x3FE0000000000000 0x8000000000000000,
  bin .mul .f32 0x00800000 0x00800000 0x00000000,
  -- Largest subnormal and smallest normal, both ways.
  bin .add .f16 0x03FF 0x0001 0x0400,
  bin .add .f32 0x007FFFFF 0x00000001 0x00800000,
  bin .add .f64 0x000FFFFFFFFFFFFF 0x0000000000000001 0x0010000000000000,
  bin .sub .f16 0x0400 0x0001 0x03FF,
  bin .sub .f32 0x00800000 0x00000001 0x007FFFFF,
  bin .sub .f64 0x0010000000000000 0x0000000000000001 0x000FFFFFFFFFFFFF,
  bin .mul .f16 0x0400 0x3800 0x0200,
  bin .mul .f32 0x00800000 0x3F000000 0x00400000,
  bin .mul .f64 0x0010000000000000 0x3FE0000000000000 0x0008000000000000]

def overflows : List Row := [
  bin .add .f16 0x7BFF 0x7BFF 0x7C00,
  bin .add .f32 0x7F7FFFFF 0x7F7FFFFF 0x7F800000,
  bin .add .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF 0x7FF0000000000000,
  bin .mul .f16 0xFBFF 0x4000 0xFC00,
  bin .mul .f32 0xFF7FFFFF 0x40000000 0xFF800000,
  bin .mul .f64 0xFFEFFFFFFFFFFFFF 0x4000000000000000 0xFFF0000000000000,
  -- The largest number and half a unit is a tie, which goes to infinity. A little less does not.
  bin .add .f16 0x7BFF 0x4C00 0x7C00,
  bin .add .f32 0x7F7FFFFF 0x73000000 0x7F800000,
  bin .add .f64 0x7FEFFFFFFFFFFFFF 0x7C90000000000000 0x7FF0000000000000,
  bin .add .f16 0x7BFF 0x4BFF 0x7BFF,
  bin .add .f32 0x7F7FFFFF 0x72FFFFFF 0x7F7FFFFF,
  bin .add .f64 0x7FEFFFFFFFFFFFFF 0x7C8FFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF]

/-! ## Zeros, infinities and NaN, in each width -/

def one (w : Width) : Nat := match w with | .f16 => 0x3C00 | .f32 => 0x3F800000 | .f64 => 0x3FF0000000000000
def pinf (w : Width) : Nat := match w with | .f16 => 0x7C00 | .f32 => 0x7F800000 | .f64 => 0x7FF0000000000000
def minus (w : Width) : Nat := match w with | .f16 => 0x8000 | .f32 => 0x80000000 | .f64 => 0x8000000000000000
def qnan (w : Width) : Nat := match w with | .f16 => 0x7E00 | .f32 => 0x7FC00000 | .f64 => 0x7FF8000000000000

def zeros (w : Width) : List Row :=
  let n := minus w
  [bin .add w 0 0 0, bin .add w 0 n 0, bin .add w n 0 0, bin .add w n n n,
   bin .sub w 0 0 0, bin .sub w 0 n 0, bin .sub w n 0 n, bin .sub w n n 0,
   bin .mul w 0 0 0, bin .mul w 0 n n, bin .mul w n n 0, bin .mul w n (one w) n, bin .mul w 0 (n + one w) n,
   una .neg w 0 n, una .neg w n 0, bin .sub w (one w) (one w) 0, bin .add w (n + one w) (one w) 0,
   is .eq w [0, n] true, is .ne w [0, n] false, is .lt w [n, 0] false, is .le w [0, n] true,
   is .gt w [0, n] false, is .ge w [n, 0] true]

def infinities (w : Width) : List Row :=
  let i := pinf w; let j := minus w + pinf w
  [bin .add w i i i, bin .add w i j (qnan w), bin .sub w i i (qnan w), bin .sub w i j i,
   bin .sub w j j (qnan w), bin .add w i (one w) i, bin .sub w (one w) i j, bin .mul w i i i,
   bin .mul w i j j, bin .mul w j (one w) j, bin .mul w i 0 (qnan w), bin .mul w (minus w) i (qnan w),
   una .neg w i j, is .eq w [i, i] true, is .eq w [i, j] false, is .lt w [j, i] true,
   is .lt w [one w, i] true, is .gt w [one w, j] true, is .isInfinite w [i] true, is .isInfinite w [j] true,
   is .isFinite w [i] false, is .isNaN w [i] false, is .isInfinite w [one w] false,
   ⟨.inf, w, [], .float i⟩, ⟨.negInf, w, [], .float j⟩]

def nans (w : Width) : List Row :=
  let n := qnan w
  [bin .add w n (one w) n, bin .sub w (one w) n n, bin .mul w n 0 n, bin .mul w (pinf w) n n, una .neg w n n,
   is .eq w [n, n] false, is .ne w [n, n] true, is .lt w [n, one w] false, is .le w [n, n] false,
   is .gt w [n, one w] false, is .ge w [n, n] false, is .lt w [one w, n] false, is .ne w [one w, n] true,
   is .isNaN w [n] true, is .isInfinite w [n] false, is .isFinite w [n] false, is .isNaN w [0] false,
   is .isFinite w [0] true, ⟨.nan, w, [], .float n⟩]

def orders (w : Width) : List Row :=
  let o := one w; let m := minus w + one w
  [is .lt w [m, o] true, is .lt w [o, m] false, is .gt w [o, m] true, is .le w [o, o] true,
   is .ge w [o, o] true, is .lt w [o, o] false, is .gt w [o, o] false, is .lt w [o, o + 1] true,
   is .lt w [m + 1, m] true, is .ge w [m, m + 1] true, is .le w [1, 0] false, is .lt w [0, 1] true,
   is .eq w [m, m] true, is .ne w [m, o] true]

def table : List Row :=
  ties ++ carries ++ subnormals ++ overflows ++
    [Width.f16, .f32, .f64].flatMap fun w => zeros w ++ infinities w ++ nans w ++ orders w

theorem table_size : table.length = 301 := by decide +kernel
theorem table_holds : table.all Row.holds = true := by decide +kernel

theorem zeros_differ : [Width.f16, .f32, .f64].all (fun w => isZero w 0 && isZero w (minus w) &&
    !isZero w 1 && !isZero w (qnan w) && !Nat.beq 0 (minus w)) = true := by decide +kernel

/-- What has no rule is a gap, and so is a wrong number of arguments. -/
theorem gaps : [Op.div, .rem, .abs, .min, .max, .floor, .ceil, .round, .trunc, .sqrt, .totalEq, .toBits,
    .fromBits, .cast, .fromInt, .toInt].all (fun o => [Width.f16, .f32, .f64].all fun w =>
      [[], [0], [0, 0]].all fun as => decide (eval w o as = .gap o)) = true ∧
    eval .f32 .add [0] = .gap .add ∧ eval .f32 .neg [0, 0] = .gap .neg := by decide +kernel

/-! ## Literals -/

structure Lit where
  want : Option Width
  raw : String
  out : Except LiteralError (Width × Nat)

def Lit.holds (l : Lit) : Bool :=
  match literal l.want l.raw, l.out with
  | .ok (v, a), .ok (w, b) => decide (v = w) && Nat.beq a b
  | .error a, .error b => decide (a = b)
  | _, _ => false

private def ok (raw : String) (w : Width) (b : Nat) (want : Option Width := none) : Lit := ⟨want, raw, .ok (w, b)⟩

def literals : List Lit := [
  ok "0.1f32" .f32 0x3DCCCCCD, ok "0.1f16" .f16 0x2E66, ok "0.1f64" .f64 0x3FB999999999999A,
  ok "0.1" .f64 0x3FB999999999999A, ok "0.1" .f32 0x3DCCCCCD (some .f32), ok "0.1" .f16 0x2E66 (some .f16),
  ok "0.1f32" .f32 0x3DCCCCCD (some .f64),
  ok "16.0f16" .f16 0x4C00, ok "2.0f16" .f16 0x4000, ok "1024.0f16" .f16 0x6400, ok "1.0f32" .f32 0x3F800000,
  ok "0.0f32" .f32 0, ok "0f16" .f16 0, ok "20.0" .f64 0x4034000000000000, ok "1f32" .f32 0x3F800000,
  ok "1e3" .f64 0x408F400000000000, ok "1_0.5e-1f32" .f32 0x3F866666, ok "1.5E+2f16" .f16 0x58B0,
  -- One rounding, where two through `f64` give another result.
  ok "1.0004882812500000001f16" .f16 0x3C01, ok "1.00048828125f16" .f16 0x3C00,
  ok "1.00146484375f16" .f16 0x3C02,
  ok "1.00000005960464477540f32" .f32 0x3F800001, ok "1.000000059604644775390625f32" .f32 0x3F800000,
  ok "1.0000000596046447753906250000000000000001f32" .f32 0x3F800001,
  ok "1.000000178813934326171875f32" .f32 0x3F800002,
  -- The limits of each width.
  ok "65504.0f16" .f16 0x7BFF, ok "65519.9999999999999999999f16" .f16 0x7BFF, ok "65520.0f16" .f16 0x7C00,
  ok "3.4028234663852886e38f32" .f32 0x7F7FFFFF, ok "3.4028235677973366e38f32" .f32 0x7F7FFFFF,
  ok "3.4028235677973367e38f32" .f32 0x7F800000,
  ok "1.7976931348623157e308" .f64 0x7FEFFFFFFFFFFFFF, ok "1.7976931348623159e308" .f64 0x7FF0000000000000,
  ok "0.000000059604644775390625f16" .f16 0x0001, ok "0.0000000298023223876953125f16" .f16 0x0000,
  ok "0.00000002980232238769531250001f16" .f16 0x0001,
  ok "1e-45f32" .f32 0x00000001, ok "7e-46f32" .f32 0x00000000, ok "1.1754943508222875e-38f32" .f32 0x00800000,
  ok "4.9e-324" .f64 0x0000000000000001, ok "2.4e-324" .f64 0x0000000000000000,
  ok "2.2250738585072014e-308" .f64 0x0010000000000000, ok "2.2250738585072011e-308" .f64 0x000FFFFFFFFFFFFF,
  -- Exponents of any size.
  ok "1e1000000000000000f16" .f16 0x7C00, ok "1e-1000000000000000f32" .f32 0,
  ok "0e1000000000000000" .f64 0, ok "0.000000000000000000000000000001e30f16" .f16 0x3C00,
  ⟨none, "1.5f8", .error .f8⟩, ⟨none, "0f8", .error .f8⟩]
  ++ ["", "12", "1_000", ".5", "5.", "1e", "1e+", "1.2.3", "1._5", "_1.0", "-1.0", "+1.0", " 1.0", "1.0 ", "abc",
      "1.0f", "1.0f128", "1.0f32f32", "0x1.0", "NaN", "inf", "1.0u8"].map fun s => ⟨none, s, .error .syntax⟩

theorem literals_size : literals.length = 71 := by decide +kernel
theorem literals_hold : literals.all Lit.holds = true := by decide +kernel

/-! ## `fp_drift_vs_rational.spock` -/

/-- A state of the example. The sum in `Rational` is a value of `V11Core`. -/
structure Drift where
  rational : V
  sum : Nat
  gain : Nat
  steps : Nat

def lit (raw : String) : Nat := match literal none raw with | .ok (_, b) => b | .error _ => 0

def Drift.init : Drift := ⟨.con 0 [.int 0, .int 1], lit "0.0f32", lit "16.0f16", 0⟩

def tenth (v : V) : V :=
  match v with
  | .con 0 [.int n, .int d] => match ratArith .add n d 1 10 with | .ok v => v | _ => .bool false
  | _ => .bool false

def Drift.both (s : Drift) : Drift where
  rational := tenth s.rational
  sum := add .f32 s.sum (lit "0.1f32")
  gain := if lt .f16 s.gain (lit "1024.0f16") then mul .f16 s.gain (lit "2.0f16") else s.gain
  steps := s.steps + 1

def Drift.unclamped (s : Drift) : Drift :=
  let doubled := mul .f16 s.gain (lit "2.0f16")
  { s with gain := if s.steps < 12 then doubled else sub .f16 doubled doubled, steps := s.steps + 1 }

/-- Each action is deterministic, so a run is a list. -/
def run (next : Drift → Drift) : Nat → Drift → List Drift
  | 0, s => [s]
  | n + 1, s => s :: run next n (next s)

def Drift.rationalOne (s : Drift) : Bool := s.steps != 10 || s.rational.same (.con 0 [.int 1, .int 1])
def Drift.sumOne (s : Drift) : Bool := s.steps != 10 || eq .f32 s.sum (lit "1.0f32")
def Drift.gainFinite (s : Drift) : Bool := !isNaN .f16 s.gain && !isInf .f16 s.gain

/-- Adding `0.1f32` ten times gives the float above 1. -/
theorem drift_sums : (run .both 10 .init).map Drift.sum =
    [0x00000000, 0x3DCCCCCD, 0x3E4CCCCD, 0x3E99999A, 0x3ECCCCCD, 0x3F000000, 0x3F19999A, 0x3F333334,
     0x3F4CCCCE, 0x3F666668, 0x3F800001] := by decide +kernel

/-- `f32_accumulation_drift` fails at step 10 and not before. -/
theorem drift_fails : (run .both 10 .init).map Drift.sumOne = List.replicate 10 true ++ [false] := by
  decide +kernel

/-- `exact_rational_sum` holds in all eleven states. -/
theorem rational_holds :
    (run .both 10 .init).all (fun s => s.rationalOne && s.gainFinite) = true := by decide +kernel

/-- Twelve doublings of 16 overflow, and the next step subtracts infinity from itself. -/
theorem gain_bits : (run .unclamped 14 .init).map Drift.gain =
    [0x4C00, 0x5000, 0x5400, 0x5800, 0x5C00, 0x6000, 0x6400, 0x6800, 0x6C00, 0x7000, 0x7400, 0x7800,
     0x7C00, 0x7E00, 0x7E00] := by decide +kernel

/-- `f16_overflow_nan` fails at step 12, on an infinity and not on a NaN. -/
theorem gain_fails : (run .unclamped 12 .init).map Drift.gainFinite = List.replicate 12 true ++ [false] ∧
    isInf .f16 0x7C00 = true ∧ isNaN .f16 0x7C00 = false ∧ sub .f16 0x7C00 0x7C00 = 0x7E00 := by
  decide +kernel

/-! ## The wire -/

def refusals : List (Width × Wire × WireError) := [
  -- Another width, also one whose bits fit.
  (.f32, ⟨64, 0x3FF0000000000000⟩, .width), (.f32, ⟨16, 0x3C00⟩, .width), (.f16, ⟨32, 0x3C00⟩, .width),
  (.f64, ⟨32, 0x3F800001⟩, .width), (.f16, ⟨8, 0x38⟩, .width), (.f16, ⟨0, 0⟩, .width),
  -- Too many bits.
  (.f16, ⟨16, 0x10000⟩, .range), (.f32, ⟨32, 0x100000000⟩, .range), (.f64, ⟨64, 0x10000000000000000⟩, .range),
  -- NaN with a sign, with a payload, and signalling.
  (.f16, ⟨16, 0xFE00⟩, .nan), (.f16, ⟨16, 0x7E01⟩, .nan), (.f16, ⟨16, 0x7C01⟩, .nan),
  (.f32, ⟨32, 0xFFC00000⟩, .nan), (.f32, ⟨32, 0x7FC00001⟩, .nan), (.f32, ⟨32, 0x7F800001⟩, .nan),
  (.f64, ⟨64, 0xFFF8000000000000⟩, .nan), (.f64, ⟨64, 0x7FF8000000000001⟩, .nan),
  (.f64, ⟨64, 0x7FF0000000000001⟩, .nan)]

def refused (r : Width × Wire × WireError) : Bool :=
  match decode r.1 r.2.1 with | .error e => decide (e = r.2.2) | .ok _ => false

theorem refusals_hold : refusals.all refused = true := by decide +kernel

/-- Both zeros, the infinities and NaN come back as they were. -/
theorem wire_keeps : [Width.f16, .f32, .f64].all (fun w =>
    [0, minus w, 1, minus w + 1, one w, pinf w, minus w + pinf w, qnan w].all fun b =>
      match decode w (encode w b), ofV w (toV w b) with
      | .ok c, some d => Nat.beq b c && Nat.beq b d
      | _, _ => false) = true := by decide +kernel

/-- The last sum of the trace with one bit changed is another state, and not a repair of it. -/
theorem altered_bit : canonical .f32 0x3F800000 = true ∧
    (toV .f32 0x3F800000).same (toV .f32 0x3F800001) = false ∧
    (toV .f32 0x80000000).same (toV .f32 0) = false := by decide +kernel

/-- Unsigned bits would put the negative numbers last, and the larger of them first. -/
theorem key_order :
    ([0xC0000000, 0xBF800000, 0x80000001, 0x80000000, 0, 1, 0x3F800000, 0x7F800000, 0x7FC00000].map
      (key .f32)).Pairwise (· < ·) ∧ ¬ [0xBF800000, 0x80000000, 0].Pairwise (· < ·) := by decide +kernel

end F0.V11.Ieee
