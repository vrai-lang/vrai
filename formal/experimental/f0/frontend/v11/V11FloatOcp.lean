import V11FloatOpVectors

/-!
# OCP `f8`, E4M3FN

What is particular to this width, for all of its 256 encodings, and its test vectors. The bits are
written out as in `V11FloatVectors`, from exact fractions in another program, and `controls/float` gives
every row, every encoding and every pair of encodings to Rust.
-/

namespace F0.V11.Ieee

/-! ## Every encoding -/

/-- Two encodings are NaN, and only the one without a sign is kept. No encoding is an infinity. -/
theorem f8_encodings : (List.range 256).all (fun b =>
    isNaN .f8 b == (Nat.beq b 0x7F || Nat.beq b 0xFF) && !isInf .f8 b &&
    canonical .f8 b == !Nat.beq b 0xFF && Nat.beq (ofBits .f8 b) (if Nat.beq b 0xFF then 0x7F else b) &&
    isZero .f8 b == (Nat.beq b 0 || Nat.beq b 0x80)) = true := by decide +kernel

/-- The largest number is 448, which is `14 * 2^14` units of `2^-9`. -/
theorem f8_largest : unpack .f8 0x7E = .fin false 14 14 ∧ unpack .f8 0xFE = .fin true 14 14 ∧
    14 * 2 ^ 14 = 448 * 2 ^ Width.f8.unit ∧ Width.f8.limit = 480 * 2 ^ Width.f8.unit := by decide +kernel

/-- **Overflow is the NaN without a sign**, on either side of zero. -/
theorem f8_overflow {n : Bool} {num den : Nat} (h : Width.f8.limit ≤ rounded .f8 num den) :
    round .f8 n num den = 0x7F := round_over h

/-- So are the infinities of the other widths. -/
theorem f8_infinity {v : Width} {n : Bool} (h : v.hasInf = true) : convert v .f8 (v.big n) = 0x7F :=
  convert_inf h

/-- No operation gives `0xFF`, since each gives canonical bits. -/
theorem f8_unsigned {b : Nat} (h : canonical .f8 b = true) : b ≠ 0xFF := by
  rintro rfl
  exact absurd h (by decide +kernel)

/-! ## Vectors -/

/-- Results. 464 is the tie between 448 and a 480 that does not exist, and goes to 448. -/
def f8Results : List Row := [
  bin .add .f8 0x7E 0x58 0x7E, bin .add .f8 0xFE 0xD8 0xFE, bin .add .f8 0x7E 0x59 0x7F,
  bin .add .f8 0xFE 0xD9 0x7F, bin .add .f8 0x7E 0x60 0x7F, bin .add .f8 0xFE 0xE0 0x7F,
  bin .add .f8 0x7E 0x7E 0x7F, bin .add .f8 0xFE 0xFE 0x7F, bin .add .f8 0x7D 0x64 0x7E,
  bin .add .f8 0x38 0x18 0x38, bin .add .f8 0x39 0x18 0x3A, bin .add .f8 0xB8 0x98 0xB8,
  bin .add .f8 0x3F 0x18 0x40, bin .add .f8 0x7E 0xFE 0x00, bin .sub .f8 0xFE 0x58 0xFE,
  bin .sub .f8 0xFE 0x59 0x7F, bin .sub .f8 0xFE 0x60 0x7F, bin .sub .f8 0x7E 0xE0 0x7F,
  bin .sub .f8 0x38 0x39 0xA0, bin .mul .f8 0x60 0x56 0x7E, bin .mul .f8 0x60 0x57 0x7F,
  bin .mul .f8 0xE0 0x57 0x7F, bin .mul .f8 0xE0 0x56 0xFE, bin .mul .f8 0x7E 0x40 0x7F,
  bin .mul .f8 0xFE 0x40 0x7F, bin .mul .f8 0xFE 0x7E 0x7F, bin .mul .f8 0x5B 0x5B 0x7F,
  bin .mul .f8 0xDB 0x5B 0x7F, bin .mul .f8 0x39 0x3C 0x3E, bin .mul .f8 0x3B 0x3C 0x40,
  bin .div .f8 0x38 0x44 0x2B, bin .div .f8 0xB8 0x44 0xAB, bin .div .f8 0x7E 0x30 0x7F,
  bin .div .f8 0xFE 0x30 0x7F, bin .div .f8 0x4E 0x4A 0x3B, bin .div .f8 0x7E 0x37 0x7F,
  bin .div .f8 0xFE 0x37 0x7F, bin .div .f8 0x7E 0x36 0x7F, bin .rem .f8 0x4B 0x40 0x3C,
  bin .rem .f8 0xCB 0x40 0xBC, bin .rem .f8 0x7E 0x44 0x38, bin .rem .f8 0xC8 0x40 0x80,
  bin .rem .f8 0x38 0x1D 0x1B, bin .mul .f8 0x01 0x30 0x00, bin .mul .f8 0x03 0x30 0x02,
  bin .mul .f8 0x81 0x30 0x80, bin .add .f8 0x07 0x01 0x08, bin .sub .f8 0x08 0x01 0x07,
  bin .div .f8 0x01 0x40 0x00, bin .div .f8 0x03 0x40 0x02, bin .div .f8 0x7E 0x01 0x7F,
  bin .div .f8 0xFE 0x01 0x7F, bin .div .f8 0x01 0x7E 0x00, bin .rem .f8 0x7E 0x01 0x00,
  bin .rem .f8 0x7E 0x03 0x02]

/-- Roots and whole numbers. -/
def f8Wholes : List Row := [
  una .sqrt .f8 0x01 0x13, una .sqrt .f8 0x02 0x18, una .sqrt .f8 0x03 0x1A, una .sqrt .f8 0x07 0x1F,
  una .sqrt .f8 0x08 0x20, una .sqrt .f8 0x7E 0x5B, una .sqrt .f8 0x7D 0x5A, una .sqrt .f8 0x40 0x3B,
  una .sqrt .f8 0x44 0x3E, una .sqrt .f8 0x48 0x40, una .sqrt .f8 0x1D 0x2A, una .sqrt .f8 0x37 0x37,
  una .sqrt .f8 0x39 0x38, una .floor .f8 0x30 0x00, una .ceil .f8 0x30 0x38, una .round .f8 0x30 0x00,
  una .trunc .f8 0x30 0x00, una .floor .f8 0x3C 0x38, una .ceil .f8 0x3C 0x40, una .round .f8 0x3C 0x40,
  una .trunc .f8 0x3C 0x38, una .floor .f8 0x42 0x40, una .ceil .f8 0x42 0x44, una .round .f8 0x42 0x40,
  una .trunc .f8 0x42 0x40, una .floor .f8 0xB0 0xB8, una .ceil .f8 0xB0 0x80, una .round .f8 0xB0 0x80,
  una .trunc .f8 0xB0 0x80, una .floor .f8 0xBC 0xC0, una .ceil .f8 0xBC 0xB8, una .round .f8 0xBC 0xC0,
  una .trunc .f8 0xBC 0xB8, una .floor .f8 0xC2 0xC4, una .ceil .f8 0xC2 0xC0, una .round .f8 0xC2 0xC0,
  una .trunc .f8 0xC2 0xC0, una .floor .f8 0x34 0x00, una .ceil .f8 0x34 0x38, una .round .f8 0x34 0x38,
  una .trunc .f8 0x34 0x00, una .floor .f8 0xA8 0xB8, una .ceil .f8 0xA8 0x80, una .round .f8 0xA8 0x80,
  una .trunc .f8 0xA8 0x80, una .floor .f8 0xC7 0xC8, una .ceil .f8 0xC7 0xC4, una .round .f8 0xC7 0xC8,
  una .trunc .f8 0xC7 0xC4, una .floor .f8 0x57 0x57, una .ceil .f8 0x57 0x57, una .round .f8 0x57 0x57,
  una .trunc .f8 0x57 0x57, una .floor .f8 0x7E 0x7E, una .ceil .f8 0x7E 0x7E, una .round .f8 0x7E 0x7E,
  una .trunc .f8 0x7E 0x7E, una .floor .f8 0xFE 0xFE, una .ceil .f8 0xFE 0xFE, una .round .f8 0xFE 0xFE,
  una .trunc .f8 0xFE 0xFE]

/-- Conversions in both directions, with the neighbours of ±464. -/
def f8Casts : List Row := [
  to .f16 .f8 0x5F00 0x7E, to .f16 .f8 0xDF00 0xFE, to .f16 .f8 0x5F40 0x7E, to .f16 .f8 0xDF40 0xFE,
  to .f16 .f8 0x5F44 0x7F, to .f16 .f8 0xDF44 0x7F, to .f16 .f8 0x5F80 0x7F, to .f16 .f8 0xDF80 0x7F,
  to .f16 .f8 0x5FD0 0x7F, to .f16 .f8 0xDFD0 0x7F, to .f16 .f8 0x7BFF 0x7F, to .f16 .f8 0xFBFF 0x7F,
  to .f16 .f8 0x5F3F 0x7E, to .f16 .f8 0xDF3F 0xFE, to .f16 .f8 0x5F41 0x7F, to .f16 .f8 0xDF41 0x7F,
  to .f16 .f8 0x1400 0x00, to .f16 .f8 0x1401 0x01, to .f16 .f8 0x9400 0x80, to .f16 .f8 0x1A00 0x02,
  to .f16 .f8 0x3C40 0x38, to .f16 .f8 0x3CC0 0x3A, to .f16 .f8 0x3C41 0x39, to .f16 .f8 0x7C00 0x7F,
  to .f16 .f8 0xFC00 0x7F, to .f16 .f8 0x7E00 0x7F, to .f8 .f16 0x00 0x0000, to .f8 .f16 0x80 0x8000,
  to .f8 .f16 0x01 0x1800, to .f8 .f16 0x81 0x9800, to .f8 .f16 0x07 0x2300, to .f8 .f16 0x08 0x2400,
  to .f8 .f16 0x1D 0x2E80, to .f8 .f16 0x7E 0x5F00, to .f8 .f16 0xFE 0xDF00, to .f8 .f16 0x7F 0x7E00,
  to .f32 .f8 0x43E00000 0x7E, to .f32 .f8 0xC3E00000 0xFE, to .f32 .f8 0x43E80000 0x7E,
  to .f32 .f8 0xC3E80000 0xFE, to .f32 .f8 0x43E88000 0x7F, to .f32 .f8 0xC3E88000 0x7F,
  to .f32 .f8 0x43F00000 0x7F, to .f32 .f8 0xC3F00000 0x7F, to .f32 .f8 0x43FA0000 0x7F,
  to .f32 .f8 0xC3FA0000 0x7F, to .f32 .f8 0x477FE000 0x7F, to .f32 .f8 0xC77FE000 0x7F,
  to .f32 .f8 0x43E7FFFF 0x7E, to .f32 .f8 0xC3E7FFFF 0xFE, to .f32 .f8 0x43E80001 0x7F,
  to .f32 .f8 0xC3E80001 0x7F, to .f32 .f8 0x3A800000 0x00, to .f32 .f8 0x3A800001 0x01,
  to .f32 .f8 0xBA800000 0x80, to .f32 .f8 0x3B400000 0x02, to .f32 .f8 0x3F880000 0x38,
  to .f32 .f8 0x3F980000 0x3A, to .f32 .f8 0x3F880001 0x39, to .f32 .f8 0x7F800000 0x7F,
  to .f32 .f8 0xFF800000 0x7F, to .f32 .f8 0x7FC00000 0x7F, to .f8 .f32 0x00 0x00000000,
  to .f8 .f32 0x80 0x80000000, to .f8 .f32 0x01 0x3B000000, to .f8 .f32 0x81 0xBB000000,
  to .f8 .f32 0x07 0x3C600000, to .f8 .f32 0x08 0x3C800000, to .f8 .f32 0x1D 0x3DD00000,
  to .f8 .f32 0x7E 0x43E00000, to .f8 .f32 0xFE 0xC3E00000, to .f8 .f32 0x7F 0x7FC00000,
  to .f64 .f8 0x407C000000000000 0x7E, to .f64 .f8 0xC07C000000000000 0xFE,
  to .f64 .f8 0x407D000000000000 0x7E, to .f64 .f8 0xC07D000000000000 0xFE,
  to .f64 .f8 0x407D100000000000 0x7F, to .f64 .f8 0xC07D100000000000 0x7F,
  to .f64 .f8 0x407E000000000000 0x7F, to .f64 .f8 0xC07E000000000000 0x7F,
  to .f64 .f8 0x407F400000000000 0x7F, to .f64 .f8 0xC07F400000000000 0x7F,
  to .f64 .f8 0x40EFFC0000000000 0x7F, to .f64 .f8 0xC0EFFC0000000000 0x7F,
  to .f64 .f8 0x407CFFFFFFFFFFFF 0x7E, to .f64 .f8 0xC07CFFFFFFFFFFFF 0xFE,
  to .f64 .f8 0x407D000000000001 0x7F, to .f64 .f8 0xC07D000000000001 0x7F,
  to .f64 .f8 0x3F50000000000000 0x00, to .f64 .f8 0x3F50000000000001 0x01,
  to .f64 .f8 0xBF50000000000000 0x80, to .f64 .f8 0x3F68000000000000 0x02,
  to .f64 .f8 0x3FF1000000000000 0x38, to .f64 .f8 0x3FF3000000000000 0x3A,
  to .f64 .f8 0x3FF1000000000001 0x39, to .f64 .f8 0x7FF0000000000000 0x7F,
  to .f64 .f8 0xFFF0000000000000 0x7F, to .f64 .f8 0x7FF8000000000000 0x7F,
  to .f8 .f64 0x00 0x0000000000000000, to .f8 .f64 0x80 0x8000000000000000,
  to .f8 .f64 0x01 0x3F60000000000000, to .f8 .f64 0x81 0xBF60000000000000,
  to .f8 .f64 0x07 0x3F8C000000000000, to .f8 .f64 0x08 0x3F90000000000000,
  to .f8 .f64 0x1D 0x3FBA000000000000, to .f8 .f64 0x7E 0x407C000000000000,
  to .f8 .f64 0xFE 0xC07C000000000000, to .f8 .f64 0x7F 0x7FF8000000000000]

/-- To and from `Int`. -/
def f8Ints : List Row := [
  ⟨.fromInt, .f8, [.int (0)], .val (.float .f8 0x00)⟩, ⟨.fromInt, .f8, [.int (1)], .val (.float .f8 0x38)⟩,
  ⟨.fromInt, .f8, [.int (-1)], .val (.float .f8 0xB8)⟩,
  ⟨.fromInt, .f8, [.int (17)], .val (.float .f8 0x58)⟩,
  ⟨.fromInt, .f8, [.int (19)], .val (.float .f8 0x5A)⟩,
  ⟨.fromInt, .f8, [.int (-17)], .val (.float .f8 0xD8)⟩,
  ⟨.fromInt, .f8, [.int (448)], .val (.float .f8 0x7E)⟩,
  ⟨.fromInt, .f8, [.int (463)], .val (.float .f8 0x7E)⟩,
  ⟨.fromInt, .f8, [.int (464)], .val (.float .f8 0x7E)⟩,
  ⟨.fromInt, .f8, [.int (-464)], .val (.float .f8 0xFE)⟩,
  ⟨.fromInt, .f8, [.int (465)], .val (.float .f8 0x7F)⟩,
  ⟨.fromInt, .f8, [.int (-465)], .val (.float .f8 0x7F)⟩,
  ⟨.fromInt, .f8, [.int (500)], .val (.float .f8 0x7F)⟩,
  ⟨.fromInt, .f8, [.int (-500)], .val (.float .f8 0x7F)⟩,
  ⟨.fromInt, .f8, [.int (9223372036854775807)], .val (.float .f8 0x7F)⟩,
  ⟨.fromInt, .f8, [.int (-9223372036854775808)], .val (.float .f8 0x7F)⟩,
  ⟨.toInt, .f8, [.float .f8 0x00], .val (.int (0))⟩, ⟨.toInt, .f8, [.float .f8 0x80], .val (.int (0))⟩,
  ⟨.toInt, .f8, [.float .f8 0x01], .val (.int (0))⟩, ⟨.toInt, .f8, [.float .f8 0x81], .val (.int (0))⟩,
  ⟨.toInt, .f8, [.float .f8 0x3C], .val (.int (1))⟩, ⟨.toInt, .f8, [.float .f8 0xBC], .val (.int (-1))⟩,
  ⟨.toInt, .f8, [.float .f8 0xB4], .val (.int (0))⟩, ⟨.toInt, .f8, [.float .f8 0x7E], .val (.int (448))⟩,
  ⟨.toInt, .f8, [.float .f8 0xFE], .val (.int (-448))⟩, ⟨.toInt, .f8, [.float .f8 0x7F], .fault .notFinite⟩]

/-- What is infinite in the other widths, and the operations that ask for it. -/
def f8Special : List Row :=
  [con .nan .f8 0x7F, con .inf .f8 0x7F, con .negInf .f8 0x7F, una .neg .f8 0x7F 0x7F, una .neg .f8 0x7E 0xFE,
   una .abs .f8 0xFE 0x7E, una .abs .f8 0x80 0, una .abs .f8 0x7F 0x7F, una .sqrt .f8 0x80 0x80,
   una .sqrt .f8 0xB8 0x7F, una .sqrt .f8 0x7F 0x7F, bin .div .f8 0x38 0 0x7F, bin .div .f8 0xB8 0 0x7F,
   bin .div .f8 0 0 0x7F, bin .rem .f8 0x38 0 0x7F, bin .div .f8 0x80 0x38 0x80,
   bin .min .f8 0x7F 0x38 0x38, bin .max .f8 0x38 0x7F 0x38, bin .min .f8 0x7F 0x7F 0x7F,
   bin .min .f8 0 0x80 0x80, bin .max .f8 0x80 0 0, bin .min .f8 0x7E 0xFE 0xFE, bin .max .f8 0x7E 0xFE 0x7E,
   is .isInfinite .f8 [0x7E] false, is .isInfinite .f8 [0x7F] false, is .isFinite .f8 [0x7E] true,
   is .isFinite .f8 [0x7F] false, is .totalEq .f8 [0x7F, 0x7F] true, is .totalEq .f8 [0, 0x80] false,
   ⟨.toBits, .f8, [.float .f8 0xFE], .val (.bits 8 0xFE)⟩, ⟨.fromBits, .f8, [.bits 8 0xFE], .val (.float .f8 0xFE)⟩,
   ⟨.fromBits, .f8, [.bits 8 0xFF], .val (.float .f8 0x7F)⟩]

def f8Table : List Row :=
  f8Results ++ f8Wholes ++ f8Casts ++ f8Ints ++ f8Special ++ zeros .f8 ++ nans .f8 ++ orders .f8

theorem f8Table_size : f8Table.length = 338 := by decide +kernel
theorem f8Table_holds : f8Table.all Row.holds = true := by decide +kernel

/-- Literals are rounded once, from their exact value. -/
def f8Literals : List Lit := [
  ⟨none, "0f8", .ok (.f8, 0x00)⟩, ⟨none, "1.0f8", .ok (.f8, 0x38)⟩, ⟨none, "1.5f8", .ok (.f8, 0x3C)⟩,
  ⟨none, "0.1f8", .ok (.f8, 0x1D)⟩, ⟨none, "448.0f8", .ok (.f8, 0x7E)⟩,
  ⟨none, "463.99999999999999999999f8", .ok (.f8, 0x7E)⟩, ⟨none, "464.0f8", .ok (.f8, 0x7E)⟩,
  ⟨none, "464.00000000000000000001f8", .ok (.f8, 0x7F)⟩, ⟨none, "465.0f8", .ok (.f8, 0x7F)⟩,
  ⟨none, "480.0f8", .ok (.f8, 0x7F)⟩, ⟨none, "500.0f8", .ok (.f8, 0x7F)⟩,
  ⟨none, "4.64e2f8", .ok (.f8, 0x7E)⟩, ⟨none, "1e30f8", .ok (.f8, 0x7F)⟩,
  ⟨none, "1e1000000000000000f8", .ok (.f8, 0x7F)⟩, ⟨none, "1e-1000000000000000f8", .ok (.f8, 0x00)⟩,
  ⟨none, "0.0009765625f8", .ok (.f8, 0x00)⟩, ⟨none, "0.00097656250000000000001f8", .ok (.f8, 0x01)⟩,
  ⟨none, "0.0029296875f8", .ok (.f8, 0x02)⟩, ⟨none, "1.0625f8", .ok (.f8, 0x38)⟩,
  ⟨none, "1.06250000000000000001f8", .ok (.f8, 0x39)⟩, ⟨none, "1.1875f8", .ok (.f8, 0x3A)⟩,
  ⟨some .f8, "0.1", .ok (.f8, 0x1D)⟩, ⟨some .f64, "2.0f8", .ok (.f8, 0x40)⟩]

theorem f8Literals_size : f8Literals.length = 23 := by decide +kernel
theorem f8Literals_hold : f8Literals.all Lit.holds = true := by decide +kernel

/-! ## Order and wire -/

/-- All 255 canonical floats, from -448 to NaN, each less than the next as a value of a set or a map. -/
theorem f8_order :
    let line := (List.range 127).reverse.map (· + 0x80) ++ List.range 128
    line.length = 255 ∧ (line.zip line.tail).all (fun (a, b) =>
      (toV .f8 a).cmp (toV .f8 b) == .lt && totalCmp .f8 a b == .lt) = true := by decide +kernel

/-- The wire keeps every canonical float, and refuses the NaN with a sign, another width and more bits. -/
theorem f8_wire : (List.range 256).all (fun b =>
      match decode .f8 ⟨8, b⟩, ofV .f8 (toV .f8 b) with
      | .ok c, some d => Nat.beq b c && Nat.beq b d && !Nat.beq b 0xFF
      | _, _ => Nat.beq b 0xFF) = true ∧
    refused (.f8, ⟨8, 0xFF⟩, .nan) = true ∧ refused (.f8, ⟨8, 0x100⟩, .range) = true ∧
    refused (.f8, ⟨16, 0x38⟩, .width) = true := by decide +kernel

end F0.V11.Ieee
