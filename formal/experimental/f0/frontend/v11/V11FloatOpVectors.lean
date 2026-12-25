import V11FloatVectors

/-!
# Test vectors of division, roots, whole numbers and conversions

As in `V11FloatVectors`, the bits are written out, here from exact fractions in another program, and
`controls/float` gives every row to Rust.
-/

namespace F0.V11.Ieee

/-! ## Numbers -/

/-- Thirds and tenths, results at each limit, and quotients of subnormals, of which some are ties. -/
def quotients : List Row := [
  bin .div .f16 0x3C00 0x4200 0x3555, bin .div .f16 0x4000 0x4200 0x3955, bin .div .f16 0xBC00 0x4900 0xAE66,
  bin .div .f16 0x4700 0xC500 0xBD9A, bin .div .f16 0x3C01 0x3C02 0x3BFE, bin .div .f16 0x7BFF 0x3800 0x7C00,
  bin .div .f16 0x7BFF 0x7BFE 0x3C01, bin .div .f16 0x7BFF 0x0001 0x7C00, bin .div .f16 0x0001 0x7BFF 0x0000,
  bin .div .f16 0x0001 0x4000 0x0000, bin .div .f16 0x0003 0x4000 0x0002, bin .div .f16 0x8001 0x4000 0x8000,
  bin .div .f16 0x0400 0x4200 0x0155, bin .div .f16 0x0400 0x03FF 0x3C01, bin .div .f16 0x03FF 0x0400 0x3BFE,
  bin .div .f16 0x0005 0x0003 0x3EAB, bin .div .f32 0x3F800000 0x40400000 0x3EAAAAAB,
  bin .div .f32 0x40000000 0x40400000 0x3F2AAAAB, bin .div .f32 0xBF800000 0x41200000 0xBDCCCCCD,
  bin .div .f32 0x40E00000 0xC0A00000 0xBFB33333, bin .div .f32 0x3F800001 0x3F800002 0x3F7FFFFE,
  bin .div .f32 0x7F7FFFFF 0x3F000000 0x7F800000, bin .div .f32 0x7F7FFFFF 0x7F7FFFFE 0x3F800001,
  bin .div .f32 0x7F7FFFFF 0x00000001 0x7F800000, bin .div .f32 0x00000001 0x7F7FFFFF 0x00000000,
  bin .div .f32 0x00000001 0x40000000 0x00000000, bin .div .f32 0x00000003 0x40000000 0x00000002,
  bin .div .f32 0x80000001 0x40000000 0x80000000, bin .div .f32 0x00800000 0x40400000 0x002AAAAB,
  bin .div .f32 0x00800000 0x007FFFFF 0x3F800001, bin .div .f32 0x007FFFFF 0x00800000 0x3F7FFFFE,
  bin .div .f32 0x00000005 0x00000003 0x3FD55555,
  bin .div .f64 0x3FF0000000000000 0x4008000000000000 0x3FD5555555555555,
  bin .div .f64 0x4000000000000000 0x4008000000000000 0x3FE5555555555555,
  bin .div .f64 0xBFF0000000000000 0x4024000000000000 0xBFB999999999999A,
  bin .div .f64 0x401C000000000000 0xC014000000000000 0xBFF6666666666666,
  bin .div .f64 0x3FF0000000000001 0x3FF0000000000002 0x3FEFFFFFFFFFFFFE,
  bin .div .f64 0x7FEFFFFFFFFFFFFF 0x3FE0000000000000 0x7FF0000000000000,
  bin .div .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFE 0x3FF0000000000001,
  bin .div .f64 0x7FEFFFFFFFFFFFFF 0x0000000000000001 0x7FF0000000000000,
  bin .div .f64 0x0000000000000001 0x7FEFFFFFFFFFFFFF 0x0000000000000000,
  bin .div .f64 0x0000000000000001 0x4000000000000000 0x0000000000000000,
  bin .div .f64 0x0000000000000003 0x4000000000000000 0x0000000000000002,
  bin .div .f64 0x8000000000000001 0x4000000000000000 0x8000000000000000,
  bin .div .f64 0x0010000000000000 0x4008000000000000 0x0005555555555555,
  bin .div .f64 0x0010000000000000 0x000FFFFFFFFFFFFF 0x3FF0000000000001,
  bin .div .f64 0x000FFFFFFFFFFFFF 0x0010000000000000 0x3FEFFFFFFFFFFFFE,
  bin .div .f64 0x0000000000000005 0x0000000000000003 0x3FFAAAAAAAAAAAAB]

/-- Every pair of signs, a zero below zero, and exponents as far apart as the width has. -/
def remainders : List Row := [
  bin .rem .f16 0x4580 0x4000 0x3E00, bin .rem .f16 0xC580 0x4000 0xBE00, bin .rem .f16 0x4580 0xC000 0x3E00,
  bin .rem .f16 0xC580 0xC000 0xBE00, bin .rem .f16 0xC400 0x4000 0x8000, bin .rem .f16 0x3C00 0x2E66 0x0C00,
  bin .rem .f16 0x7BFF 0x4200 0x4000, bin .rem .f16 0x7BFF 0x0001 0x0000, bin .rem .f16 0x7BFF 0x0003 0x0002,
  bin .rem .f16 0xFBFF 0x0007 0x8005, bin .rem .f16 0x0001 0x7BFF 0x0001, bin .rem .f16 0x0401 0x0400 0x0001,
  bin .rem .f16 0x7BFF 0x7BFE 0x5000, bin .rem .f16 0x0003 0x0002 0x0001,
  bin .rem .f32 0x40B00000 0x40000000 0x3FC00000, bin .rem .f32 0xC0B00000 0x40000000 0xBFC00000,
  bin .rem .f32 0x40B00000 0xC0000000 0x3FC00000, bin .rem .f32 0xC0B00000 0xC0000000 0xBFC00000,
  bin .rem .f32 0xC0800000 0x40000000 0x80000000, bin .rem .f32 0x3F800000 0x3DCCCCCD 0x3DCCCCCB,
  bin .rem .f32 0x7F7FFFFF 0x40400000 0x00000000, bin .rem .f32 0x7F7FFFFF 0x00000001 0x00000000,
  bin .rem .f32 0x7F7FFFFF 0x00000003 0x00000000, bin .rem .f32 0xFF7FFFFF 0x00000007 0x80000000,
  bin .rem .f32 0x00000001 0x7F7FFFFF 0x00000001, bin .rem .f32 0x00800001 0x00800000 0x00000001,
  bin .rem .f32 0x7F7FFFFF 0x7F7FFFFE 0x73800000, bin .rem .f32 0x00000003 0x00000002 0x00000001,
  bin .rem .f64 0x4016000000000000 0x4000000000000000 0x3FF8000000000000,
  bin .rem .f64 0xC016000000000000 0x4000000000000000 0xBFF8000000000000,
  bin .rem .f64 0x4016000000000000 0xC000000000000000 0x3FF8000000000000,
  bin .rem .f64 0xC016000000000000 0xC000000000000000 0xBFF8000000000000,
  bin .rem .f64 0xC010000000000000 0x4000000000000000 0x8000000000000000,
  bin .rem .f64 0x3FF0000000000000 0x3FB999999999999A 0x3FB9999999999996,
  bin .rem .f64 0x7FEFFFFFFFFFFFFF 0x4008000000000000 0x4000000000000000,
  bin .rem .f64 0x7FEFFFFFFFFFFFFF 0x0000000000000001 0x0000000000000000,
  bin .rem .f64 0x7FEFFFFFFFFFFFFF 0x0000000000000003 0x0000000000000002,
  bin .rem .f64 0xFFEFFFFFFFFFFFFF 0x0000000000000007 0x8000000000000005,
  bin .rem .f64 0x0000000000000001 0x7FEFFFFFFFFFFFFF 0x0000000000000001,
  bin .rem .f64 0x0010000000000001 0x0010000000000000 0x0000000000000001,
  bin .rem .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFE 0x7CA0000000000000,
  bin .rem .f64 0x0000000000000003 0x0000000000000002 0x0000000000000001]

/-- Squares, numbers between them, subnormals, and the neighbours of 1. -/
def roots : List Row := [
  una .sqrt .f16 0x4000 0x3DA8, una .sqrt .f16 0x4200 0x3EEE, una .sqrt .f16 0x4400 0x4000,
  una .sqrt .f16 0x4500 0x4079, una .sqrt .f16 0x3400 0x3800, una .sqrt .f16 0x2E66 0x350F,
  una .sqrt .f16 0x0001 0x0C00, una .sqrt .f16 0x0002 0x0DA8, una .sqrt .f16 0x0003 0x0EEE,
  una .sqrt .f16 0x03FF 0x1FFF, una .sqrt .f16 0x0400 0x2000, una .sqrt .f16 0x7BFF 0x5BFF,
  una .sqrt .f16 0x7BFE 0x5BFF, una .sqrt .f16 0x3BFF 0x3BFF, una .sqrt .f16 0x3C01 0x3C00,
  una .sqrt .f16 0x3C02 0x3C01, una .sqrt .f32 0x40000000 0x3FB504F3, una .sqrt .f32 0x40400000 0x3FDDB3D7,
  una .sqrt .f32 0x40800000 0x40000000, una .sqrt .f32 0x40A00000 0x400F1BBD,
  una .sqrt .f32 0x3E800000 0x3F000000, una .sqrt .f32 0x3DCCCCCD 0x3EA1E89B,
  una .sqrt .f32 0x00000001 0x1A3504F3, una .sqrt .f32 0x00000002 0x1A800000,
  una .sqrt .f32 0x00000003 0x1A9CC471, una .sqrt .f32 0x007FFFFF 0x1FFFFFFF,
  una .sqrt .f32 0x00800000 0x20000000, una .sqrt .f32 0x7F7FFFFF 0x5F7FFFFF,
  una .sqrt .f32 0x7F7FFFFE 0x5F7FFFFF, una .sqrt .f32 0x3F7FFFFF 0x3F7FFFFF,
  una .sqrt .f32 0x3F800001 0x3F800000, una .sqrt .f32 0x3F800002 0x3F800001,
  una .sqrt .f64 0x4000000000000000 0x3FF6A09E667F3BCD, una .sqrt .f64 0x4008000000000000 0x3FFBB67AE8584CAA,
  una .sqrt .f64 0x4010000000000000 0x4000000000000000, una .sqrt .f64 0x4014000000000000 0x4001E3779B97F4A8,
  una .sqrt .f64 0x3FD0000000000000 0x3FE0000000000000, una .sqrt .f64 0x3FB999999999999A 0x3FD43D136248490F,
  una .sqrt .f64 0x0000000000000001 0x1E60000000000000, una .sqrt .f64 0x0000000000000002 0x1E66A09E667F3BCD,
  una .sqrt .f64 0x0000000000000003 0x1E6BB67AE8584CAA, una .sqrt .f64 0x000FFFFFFFFFFFFF 0x1FFFFFFFFFFFFFFF,
  una .sqrt .f64 0x0010000000000000 0x2000000000000000, una .sqrt .f64 0x7FEFFFFFFFFFFFFF 0x5FEFFFFFFFFFFFFF,
  una .sqrt .f64 0x7FEFFFFFFFFFFFFE 0x5FEFFFFFFFFFFFFF, una .sqrt .f64 0x3FEFFFFFFFFFFFFF 0x3FEFFFFFFFFFFFFF,
  una .sqrt .f64 0x3FF0000000000001 0x3FF0000000000000, una .sqrt .f64 0x3FF0000000000002 0x3FF0000000000001]

/-- Halves and what is beside them, and the last numbers that are not whole. -/
def wholes : List Row := [
  una .floor .f16 0x3800 0x0000, una .floor .f16 0x3E00 0x3C00, una .floor .f16 0x4100 0x4000,
  una .floor .f16 0xB800 0xBC00, una .floor .f16 0xBE00 0xC000, una .floor .f16 0xC100 0xC200,
  una .floor .f16 0x3A00 0x0000, una .floor .f16 0xB400 0xBC00, una .floor .f16 0xC380 0xC400,
  una .floor .f16 0x3BFF 0x0000, una .floor .f16 0x3801 0x0000, una .floor .f16 0x63FF 0x63FE,
  una .floor .f16 0xE3FF 0xE400, una .floor .f16 0x6401 0x6401, una .floor .f16 0x7BFF 0x7BFF,
  una .ceil .f16 0x3800 0x3C00, una .ceil .f16 0x3E00 0x4000, una .ceil .f16 0x4100 0x4200,
  una .ceil .f16 0xB800 0x8000, una .ceil .f16 0xBE00 0xBC00, una .ceil .f16 0xC100 0xC000,
  una .ceil .f16 0x3A00 0x3C00, una .ceil .f16 0xB400 0x8000, una .ceil .f16 0xC380 0xC200,
  una .ceil .f16 0x3BFF 0x3C00, una .ceil .f16 0x3801 0x3C00, una .ceil .f16 0x63FF 0x6400,
  una .ceil .f16 0xE3FF 0xE3FE, una .ceil .f16 0x6401 0x6401, una .ceil .f16 0x7BFF 0x7BFF,
  una .round .f16 0x3800 0x0000, una .round .f16 0x3E00 0x4000, una .round .f16 0x4100 0x4000,
  una .round .f16 0xB800 0x8000, una .round .f16 0xBE00 0xC000, una .round .f16 0xC100 0xC000,
  una .round .f16 0x3A00 0x3C00, una .round .f16 0xB400 0x8000, una .round .f16 0xC380 0xC400,
  una .round .f16 0x3BFF 0x3C00, una .round .f16 0x3801 0x3C00, una .round .f16 0x63FF 0x6400,
  una .round .f16 0xE3FF 0xE400, una .round .f16 0x6401 0x6401, una .round .f16 0x7BFF 0x7BFF,
  una .trunc .f16 0x3800 0x0000, una .trunc .f16 0x3E00 0x3C00, una .trunc .f16 0x4100 0x4000,
  una .trunc .f16 0xB800 0x8000, una .trunc .f16 0xBE00 0xBC00, una .trunc .f16 0xC100 0xC000,
  una .trunc .f16 0x3A00 0x0000, una .trunc .f16 0xB400 0x8000, una .trunc .f16 0xC380 0xC200,
  una .trunc .f16 0x3BFF 0x0000, una .trunc .f16 0x3801 0x0000, una .trunc .f16 0x63FF 0x63FE,
  una .trunc .f16 0xE3FF 0xE3FE, una .trunc .f16 0x6401 0x6401, una .trunc .f16 0x7BFF 0x7BFF,
  una .floor .f32 0x3F000000 0x00000000, una .floor .f32 0x3FC00000 0x3F800000,
  una .floor .f32 0x40200000 0x40000000, una .floor .f32 0xBF000000 0xBF800000,
  una .floor .f32 0xBFC00000 0xC0000000, una .floor .f32 0xC0200000 0xC0400000,
  una .floor .f32 0x3F400000 0x00000000, una .floor .f32 0xBE800000 0xBF800000,
  una .floor .f32 0xC0700000 0xC0800000, una .floor .f32 0x3F7FFFFF 0x00000000,
  una .floor .f32 0x3F000001 0x00000000, una .floor .f32 0x4AFFFFFF 0x4AFFFFFE,
  una .floor .f32 0xCAFFFFFF 0xCB000000, una .floor .f32 0x4B000001 0x4B000001,
  una .floor .f32 0x7F7FFFFF 0x7F7FFFFF, una .ceil .f32 0x3F000000 0x3F800000,
  una .ceil .f32 0x3FC00000 0x40000000, una .ceil .f32 0x40200000 0x40400000,
  una .ceil .f32 0xBF000000 0x80000000, una .ceil .f32 0xBFC00000 0xBF800000,
  una .ceil .f32 0xC0200000 0xC0000000, una .ceil .f32 0x3F400000 0x3F800000,
  una .ceil .f32 0xBE800000 0x80000000, una .ceil .f32 0xC0700000 0xC0400000,
  una .ceil .f32 0x3F7FFFFF 0x3F800000, una .ceil .f32 0x3F000001 0x3F800000,
  una .ceil .f32 0x4AFFFFFF 0x4B000000, una .ceil .f32 0xCAFFFFFF 0xCAFFFFFE,
  una .ceil .f32 0x4B000001 0x4B000001, una .ceil .f32 0x7F7FFFFF 0x7F7FFFFF,
  una .round .f32 0x3F000000 0x00000000, una .round .f32 0x3FC00000 0x40000000,
  una .round .f32 0x40200000 0x40000000, una .round .f32 0xBF000000 0x80000000,
  una .round .f32 0xBFC00000 0xC0000000, una .round .f32 0xC0200000 0xC0000000,
  una .round .f32 0x3F400000 0x3F800000, una .round .f32 0xBE800000 0x80000000,
  una .round .f32 0xC0700000 0xC0800000, una .round .f32 0x3F7FFFFF 0x3F800000,
  una .round .f32 0x3F000001 0x3F800000, una .round .f32 0x4AFFFFFF 0x4B000000,
  una .round .f32 0xCAFFFFFF 0xCB000000, una .round .f32 0x4B000001 0x4B000001,
  una .round .f32 0x7F7FFFFF 0x7F7FFFFF, una .trunc .f32 0x3F000000 0x00000000,
  una .trunc .f32 0x3FC00000 0x3F800000, una .trunc .f32 0x40200000 0x40000000,
  una .trunc .f32 0xBF000000 0x80000000, una .trunc .f32 0xBFC00000 0xBF800000,
  una .trunc .f32 0xC0200000 0xC0000000, una .trunc .f32 0x3F400000 0x00000000,
  una .trunc .f32 0xBE800000 0x80000000, una .trunc .f32 0xC0700000 0xC0400000,
  una .trunc .f32 0x3F7FFFFF 0x00000000, una .trunc .f32 0x3F000001 0x00000000,
  una .trunc .f32 0x4AFFFFFF 0x4AFFFFFE, una .trunc .f32 0xCAFFFFFF 0xCAFFFFFE,
  una .trunc .f32 0x4B000001 0x4B000001, una .trunc .f32 0x7F7FFFFF 0x7F7FFFFF,
  una .floor .f64 0x3FE0000000000000 0x0000000000000000, una .floor .f64 0x3FF8000000000000 0x3FF0000000000000,
  una .floor .f64 0x4004000000000000 0x4000000000000000, una .floor .f64 0xBFE0000000000000 0xBFF0000000000000,
  una .floor .f64 0xBFF8000000000000 0xC000000000000000, una .floor .f64 0xC004000000000000 0xC008000000000000,
  una .floor .f64 0x3FE8000000000000 0x0000000000000000, una .floor .f64 0xBFD0000000000000 0xBFF0000000000000,
  una .floor .f64 0xC00E000000000000 0xC010000000000000, una .floor .f64 0x3FEFFFFFFFFFFFFF 0x0000000000000000,
  una .floor .f64 0x3FE0000000000001 0x0000000000000000, una .floor .f64 0x432FFFFFFFFFFFFF 0x432FFFFFFFFFFFFE,
  una .floor .f64 0xC32FFFFFFFFFFFFF 0xC330000000000000, una .floor .f64 0x4330000000000001 0x4330000000000001,
  una .floor .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF, una .ceil .f64 0x3FE0000000000000 0x3FF0000000000000,
  una .ceil .f64 0x3FF8000000000000 0x4000000000000000, una .ceil .f64 0x4004000000000000 0x4008000000000000,
  una .ceil .f64 0xBFE0000000000000 0x8000000000000000, una .ceil .f64 0xBFF8000000000000 0xBFF0000000000000,
  una .ceil .f64 0xC004000000000000 0xC000000000000000, una .ceil .f64 0x3FE8000000000000 0x3FF0000000000000,
  una .ceil .f64 0xBFD0000000000000 0x8000000000000000, una .ceil .f64 0xC00E000000000000 0xC008000000000000,
  una .ceil .f64 0x3FEFFFFFFFFFFFFF 0x3FF0000000000000, una .ceil .f64 0x3FE0000000000001 0x3FF0000000000000,
  una .ceil .f64 0x432FFFFFFFFFFFFF 0x4330000000000000, una .ceil .f64 0xC32FFFFFFFFFFFFF 0xC32FFFFFFFFFFFFE,
  una .ceil .f64 0x4330000000000001 0x4330000000000001, una .ceil .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF,
  una .round .f64 0x3FE0000000000000 0x0000000000000000, una .round .f64 0x3FF8000000000000 0x4000000000000000,
  una .round .f64 0x4004000000000000 0x4000000000000000, una .round .f64 0xBFE0000000000000 0x8000000000000000,
  una .round .f64 0xBFF8000000000000 0xC000000000000000, una .round .f64 0xC004000000000000 0xC000000000000000,
  una .round .f64 0x3FE8000000000000 0x3FF0000000000000, una .round .f64 0xBFD0000000000000 0x8000000000000000,
  una .round .f64 0xC00E000000000000 0xC010000000000000, una .round .f64 0x3FEFFFFFFFFFFFFF 0x3FF0000000000000,
  una .round .f64 0x3FE0000000000001 0x3FF0000000000000, una .round .f64 0x432FFFFFFFFFFFFF 0x4330000000000000,
  una .round .f64 0xC32FFFFFFFFFFFFF 0xC330000000000000, una .round .f64 0x4330000000000001 0x4330000000000001,
  una .round .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF, una .trunc .f64 0x3FE0000000000000 0x0000000000000000,
  una .trunc .f64 0x3FF8000000000000 0x3FF0000000000000, una .trunc .f64 0x4004000000000000 0x4000000000000000,
  una .trunc .f64 0xBFE0000000000000 0x8000000000000000, una .trunc .f64 0xBFF8000000000000 0xBFF0000000000000,
  una .trunc .f64 0xC004000000000000 0xC000000000000000, una .trunc .f64 0x3FE8000000000000 0x0000000000000000,
  una .trunc .f64 0xBFD0000000000000 0x8000000000000000, una .trunc .f64 0xC00E000000000000 0xC008000000000000,
  una .trunc .f64 0x3FEFFFFFFFFFFFFF 0x0000000000000000, una .trunc .f64 0x3FE0000000000001 0x0000000000000000,
  una .trunc .f64 0x432FFFFFFFFFFFFF 0x432FFFFFFFFFFFFE, una .trunc .f64 0xC32FFFFFFFFFFFFF 0xC32FFFFFFFFFFFFE,
  una .trunc .f64 0x4330000000000001 0x4330000000000001, una .trunc .f64 0x7FEFFFFFFFFFFFFF 0x7FEFFFFFFFFFFFFF]

def to (v w : Width) (a c : Nat) : Row := ⟨.cast w, v, [.float v a], .val (.float w c)⟩

/-- Ties and the numbers beside them, the first number that overflows, half the smallest one, and wider. -/
def casts : List Row := [
  to .f64 .f32 0x3FF0000010000000 0x3F800000, to .f64 .f32 0x3FF0000010000001 0x3F800001,
  to .f64 .f32 0x3FF000000FFFFFFF 0x3F800000, to .f64 .f32 0x3FF0000030000000 0x3F800002,
  to .f64 .f32 0xBFF0000010000000 0xBF800000, to .f64 .f32 0x47EFFFFFF0000000 0x7F800000,
  to .f64 .f32 0x47EFFFFFEFFFFFFF 0x7F7FFFFF, to .f64 .f32 0x3690000000000000 0x00000000,
  to .f64 .f32 0x3690000000000001 0x00000001, to .f64 .f32 0xB690000000000000 0x80000000,
  to .f64 .f32 0xFFEFFFFFFFFFFFFF 0xFF800000, to .f64 .f32 0x3FB999999999999A 0x3DCCCCCD,
  to .f64 .f16 0x3FF0020000000000 0x3C00, to .f64 .f16 0x3FF0020000000001 0x3C01,
  to .f64 .f16 0x3FF001FFFFFFFFFF 0x3C00, to .f64 .f16 0x3FF0060000000000 0x3C02,
  to .f64 .f16 0xBFF0020000000000 0xBC00, to .f64 .f16 0x40EFFE0000000000 0x7C00,
  to .f64 .f16 0x40EFFDFFFFFFFFFF 0x7BFF, to .f64 .f16 0x3E60000000000000 0x0000,
  to .f64 .f16 0x3E60000000000001 0x0001, to .f64 .f16 0xBE60000000000000 0x8000,
  to .f64 .f16 0xFFEFFFFFFFFFFFFF 0xFC00, to .f64 .f16 0x3FB999999999999A 0x2E66,
  to .f32 .f16 0x3F801000 0x3C00, to .f32 .f16 0x3F801001 0x3C01, to .f32 .f16 0x3F800FFF 0x3C00,
  to .f32 .f16 0x3F803000 0x3C02, to .f32 .f16 0xBF801000 0xBC00, to .f32 .f16 0x477FF000 0x7C00,
  to .f32 .f16 0x477FEFFF 0x7BFF, to .f32 .f16 0x33000000 0x0000, to .f32 .f16 0x33000001 0x0001,
  to .f32 .f16 0xB3000000 0x8000, to .f32 .f16 0xFF7FFFFF 0xFC00, to .f32 .f16 0x3DCCCCCD 0x2E66,
  to .f16 .f32 0x0001 0x33800000, to .f16 .f32 0x8001 0xB3800000, to .f16 .f32 0x2E66 0x3DCCC000,
  to .f16 .f32 0x7BFF 0x477FE000, to .f16 .f32 0x03FF 0x387FC000, to .f16 .f64 0x0001 0x3E70000000000000,
  to .f16 .f64 0x8001 0xBE70000000000000, to .f16 .f64 0x2E66 0x3FB9980000000000,
  to .f16 .f64 0x7BFF 0x40EFFC0000000000, to .f16 .f64 0x03FF 0x3F0FF80000000000,
  to .f32 .f64 0x00000001 0x36A0000000000000, to .f32 .f64 0x80000001 0xB6A0000000000000,
  to .f32 .f64 0x3DCCCCCD 0x3FB99999A0000000, to .f32 .f64 0x7F7FFFFF 0x47EFFFFFE0000000,
  to .f32 .f64 0x007FFFFF 0x380FFFFFC0000000]

/-- Ties of each width. `2^60 + 2^36 + 1` goes up in `f32`, and through `f64` it would not. -/
def fromInts : List Row := [
  ⟨.fromInt, .f32, [.int (0)], .val (.float .f32 0x00000000)⟩,
  ⟨.fromInt, .f64, [.int (0)], .val (.float .f64 0x0000000000000000)⟩,
  ⟨.fromInt, .f32, [.int (1)], .val (.float .f32 0x3F800000)⟩,
  ⟨.fromInt, .f64, [.int (1)], .val (.float .f64 0x3FF0000000000000)⟩,
  ⟨.fromInt, .f32, [.int (-1)], .val (.float .f32 0xBF800000)⟩,
  ⟨.fromInt, .f64, [.int (-1)], .val (.float .f64 0xBFF0000000000000)⟩,
  ⟨.fromInt, .f32, [.int (16777217)], .val (.float .f32 0x4B800000)⟩,
  ⟨.fromInt, .f64, [.int (16777217)], .val (.float .f64 0x4170000010000000)⟩,
  ⟨.fromInt, .f32, [.int (-16777217)], .val (.float .f32 0xCB800000)⟩,
  ⟨.fromInt, .f64, [.int (-16777217)], .val (.float .f64 0xC170000010000000)⟩,
  ⟨.fromInt, .f32, [.int (16777219)], .val (.float .f32 0x4B800002)⟩,
  ⟨.fromInt, .f64, [.int (16777219)], .val (.float .f64 0x4170000030000000)⟩,
  ⟨.fromInt, .f32, [.int (9007199254740993)], .val (.float .f32 0x5A000000)⟩,
  ⟨.fromInt, .f64, [.int (9007199254740993)], .val (.float .f64 0x4340000000000000)⟩,
  ⟨.fromInt, .f32, [.int (9007199254740995)], .val (.float .f32 0x5A000000)⟩,
  ⟨.fromInt, .f64, [.int (9007199254740995)], .val (.float .f64 0x4340000000000002)⟩,
  ⟨.fromInt, .f32, [.int (-9007199254740993)], .val (.float .f32 0xDA000000)⟩,
  ⟨.fromInt, .f64, [.int (-9007199254740993)], .val (.float .f64 0xC340000000000000)⟩,
  ⟨.fromInt, .f32, [.int (1152921573326323712)], .val (.float .f32 0x5D800000)⟩,
  ⟨.fromInt, .f64, [.int (1152921573326323712)], .val (.float .f64 0x43B0000010000000)⟩,
  ⟨.fromInt, .f32, [.int (1152921573326323713)], .val (.float .f32 0x5D800001)⟩,
  ⟨.fromInt, .f64, [.int (1152921573326323713)], .val (.float .f64 0x43B0000010000000)⟩,
  ⟨.fromInt, .f32, [.int (1152921573326323711)], .val (.float .f32 0x5D800000)⟩,
  ⟨.fromInt, .f64, [.int (1152921573326323711)], .val (.float .f64 0x43B0000010000000)⟩,
  ⟨.fromInt, .f32, [.int (1152921710765277184)], .val (.float .f32 0x5D800002)⟩,
  ⟨.fromInt, .f64, [.int (1152921710765277184)], .val (.float .f64 0x43B0000030000000)⟩,
  ⟨.fromInt, .f32, [.int (4611686018427388416)], .val (.float .f32 0x5E800000)⟩,
  ⟨.fromInt, .f64, [.int (4611686018427388416)], .val (.float .f64 0x43D0000000000000)⟩,
  ⟨.fromInt, .f32, [.int (4611686018427388417)], .val (.float .f32 0x5E800000)⟩,
  ⟨.fromInt, .f64, [.int (4611686018427388417)], .val (.float .f64 0x43D0000000000001)⟩,
  ⟨.fromInt, .f32, [.int (4611686018427389440)], .val (.float .f32 0x5E800000)⟩,
  ⟨.fromInt, .f64, [.int (4611686018427389440)], .val (.float .f64 0x43D0000000000002)⟩,
  ⟨.fromInt, .f32, [.int (9223372036854775807)], .val (.float .f32 0x5F000000)⟩,
  ⟨.fromInt, .f64, [.int (9223372036854775807)], .val (.float .f64 0x43E0000000000000)⟩,
  ⟨.fromInt, .f32, [.int (-9223372036854775808)], .val (.float .f32 0xDF000000)⟩,
  ⟨.fromInt, .f64, [.int (-9223372036854775808)], .val (.float .f64 0xC3E0000000000000)⟩,
  ⟨.fromInt, .f16, [.int (0)], .val (.float .f16 0x0000)⟩,
  ⟨.fromInt, .f16, [.int (-1)], .val (.float .f16 0xBC00)⟩,
  ⟨.fromInt, .f16, [.int (2049)], .val (.float .f16 0x6800)⟩,
  ⟨.fromInt, .f16, [.int (2051)], .val (.float .f16 0x6802)⟩,
  ⟨.fromInt, .f16, [.int (-2049)], .val (.float .f16 0xE800)⟩,
  ⟨.fromInt, .f16, [.int (65504)], .val (.float .f16 0x7BFF)⟩,
  ⟨.fromInt, .f16, [.int (65519)], .val (.float .f16 0x7BFF)⟩,
  ⟨.fromInt, .f16, [.int (65520)], .val (.float .f16 0x7C00)⟩,
  ⟨.fromInt, .f16, [.int (-65520)], .val (.float .f16 0xFC00)⟩,
  ⟨.fromInt, .f16, [.int (9223372036854775807)], .val (.float .f16 0x7C00)⟩,
  ⟨.fromInt, .f16, [.int (-9223372036854775808)], .val (.float .f16 0xFC00)⟩]

/-- Toward zero, and the limits on either side of `Int`. -/
def toInts : List Row := [
  ⟨.toInt, .f16, [.float .f16 0x0000], .val (.int (0))⟩,
  ⟨.toInt, .f16, [.float .f16 0x8000], .val (.int (0))⟩,
  ⟨.toInt, .f16, [.float .f16 0x0001], .val (.int (0))⟩,
  ⟨.toInt, .f16, [.float .f16 0x8001], .val (.int (0))⟩,
  ⟨.toInt, .f16, [.float .f16 0x3E00], .val (.int (1))⟩,
  ⟨.toInt, .f16, [.float .f16 0xBE00], .val (.int (-1))⟩,
  ⟨.toInt, .f16, [.float .f16 0xBA00], .val (.int (0))⟩,
  ⟨.toInt, .f16, [.float .f16 0x67FF], .val (.int (2047))⟩,
  ⟨.toInt, .f16, [.float .f16 0x7BFF], .val (.int (65504))⟩,
  ⟨.toInt, .f16, [.float .f16 0x7C00], .fault .notFinite⟩,
  ⟨.toInt, .f16, [.float .f16 0xFC00], .fault .notFinite⟩,
  ⟨.toInt, .f16, [.float .f16 0x7E00], .fault .notFinite⟩,
  ⟨.toInt, .f32, [.float .f32 0x00000000], .val (.int (0))⟩,
  ⟨.toInt, .f32, [.float .f32 0x80000000], .val (.int (0))⟩,
  ⟨.toInt, .f32, [.float .f32 0x00000001], .val (.int (0))⟩,
  ⟨.toInt, .f32, [.float .f32 0x80000001], .val (.int (0))⟩,
  ⟨.toInt, .f32, [.float .f32 0x3FC00000], .val (.int (1))⟩,
  ⟨.toInt, .f32, [.float .f32 0xBFC00000], .val (.int (-1))⟩,
  ⟨.toInt, .f32, [.float .f32 0xBF400000], .val (.int (0))⟩,
  ⟨.toInt, .f32, [.float .f32 0x44FFE000], .val (.int (2047))⟩,
  ⟨.toInt, .f32, [.float .f32 0x5E800000], .val (.int (4611686018427387904))⟩,
  ⟨.toInt, .f32, [.float .f32 0x7F800000], .fault .notFinite⟩,
  ⟨.toInt, .f32, [.float .f32 0xFF800000], .fault .notFinite⟩,
  ⟨.toInt, .f32, [.float .f32 0x7FC00000], .fault .notFinite⟩,
  ⟨.toInt, .f64, [.float .f64 0x0000000000000000], .val (.int (0))⟩,
  ⟨.toInt, .f64, [.float .f64 0x8000000000000000], .val (.int (0))⟩,
  ⟨.toInt, .f64, [.float .f64 0x0000000000000001], .val (.int (0))⟩,
  ⟨.toInt, .f64, [.float .f64 0x8000000000000001], .val (.int (0))⟩,
  ⟨.toInt, .f64, [.float .f64 0x3FF8000000000000], .val (.int (1))⟩,
  ⟨.toInt, .f64, [.float .f64 0xBFF8000000000000], .val (.int (-1))⟩,
  ⟨.toInt, .f64, [.float .f64 0xBFE8000000000000], .val (.int (0))⟩,
  ⟨.toInt, .f64, [.float .f64 0x409FFC0000000000], .val (.int (2047))⟩,
  ⟨.toInt, .f64, [.float .f64 0x43D0000000000000], .val (.int (4611686018427387904))⟩,
  ⟨.toInt, .f64, [.float .f64 0x7FF0000000000000], .fault .notFinite⟩,
  ⟨.toInt, .f64, [.float .f64 0xFFF0000000000000], .fault .notFinite⟩,
  ⟨.toInt, .f64, [.float .f64 0x7FF8000000000000], .fault .notFinite⟩,
  ⟨.toInt, .f32, [.float .f32 0x5EFFFFFF], .val (.int (9223371487098961920))⟩,
  ⟨.toInt, .f32, [.float .f32 0xDF000000], .val (.int (-9223372036854775808))⟩,
  ⟨.toInt, .f32, [.float .f32 0x5F000000], .fault .range⟩,
  ⟨.toInt, .f32, [.float .f32 0xDF000001], .fault .range⟩,
  ⟨.toInt, .f32, [.float .f32 0x7F7FFFFF], .fault .range⟩,
  ⟨.toInt, .f32, [.float .f32 0xFF7FFFFF], .fault .range⟩,
  ⟨.toInt, .f64, [.float .f64 0x43DFFFFFFFFFFFFF], .val (.int (9223372036854774784))⟩,
  ⟨.toInt, .f64, [.float .f64 0xC3E0000000000000], .val (.int (-9223372036854775808))⟩,
  ⟨.toInt, .f64, [.float .f64 0x43E0000000000000], .fault .range⟩,
  ⟨.toInt, .f64, [.float .f64 0xC3E0000000000001], .fault .range⟩,
  ⟨.toInt, .f64, [.float .f64 0x7FEFFFFFFFFFFFFF], .fault .range⟩,
  ⟨.toInt, .f64, [.float .f64 0xFFEFFFFFFFFFFFFF], .fault .range⟩]

/-! ## Zeros, infinities and NaN, in each width -/

def quotientLimits (w : Width) : List Row :=
  let o := one w; let i := pinf w; let q := qnan w; let n := minus w
  [bin .div w o 0 i, bin .div w o n (n + i), bin .div w (n + o) 0 (n + i), bin .div w (n + o) n i,
   bin .div w 0 0 q, bin .div w n 0 q, bin .div w i i q, bin .div w i (n + i) q, bin .div w o i 0,
   bin .div w (n + o) i n, bin .div w i 0 i, bin .div w (n + i) o (n + i), bin .div w i (n + o) (n + i),
   bin .div w 0 o 0, bin .div w n o n, bin .div w 0 (n + o) n, bin .div w q o q, bin .div w o q q]

def remainderLimits (w : Width) : List Row :=
  let o := one w; let i := pinf w; let q := qnan w; let n := minus w
  [bin .rem w o 0 q, bin .rem w o n q, bin .rem w 0 0 q, bin .rem w i o q, bin .rem w i i q, bin .rem w o i o,
   bin .rem w (n + o) i (n + o), bin .rem w 1 (n + i) 1, bin .rem w 0 i 0, bin .rem w n i n, bin .rem w 0 o 0,
   bin .rem w n o n, bin .rem w o o 0, bin .rem w (n + o) o n, bin .rem w o (n + o) 0, bin .rem w q o q,
   bin .rem w o q q, bin .rem w q i q]

def rootLimits (w : Width) : List Row :=
  let o := one w; let i := pinf w; let q := qnan w; let n := minus w
  [una .sqrt w 0 0, una .sqrt w n n, una .sqrt w o o, una .sqrt w (n + o) q, una .sqrt w (n + 1) q,
   una .sqrt w i i, una .sqrt w (n + i) q, una .sqrt w q q]

def wholeLimits (w : Width) : List Row :=
  let o := one w; let n := minus w
  [una .floor w 1 0, una .floor w (n + 1) (n + o), una .ceil w 1 o, una .ceil w (n + 1) n,
   una .round w 1 0, una .round w (n + 1) n, una .trunc w 1 0, una .trunc w (n + 1) n] ++
  [Op.floor, .ceil, .round, .trunc].flatMap fun op =>
    [0, n, o, n + o, pinf w, n + pinf w, qnan w].map fun a => una op w a a

def extremes (w : Width) : List Row :=
  let o := one w; let i := pinf w; let q := qnan w; let n := minus w
  [bin .min w 0 n n, bin .min w n 0 n, bin .max w 0 n 0, bin .max w n 0 0, bin .min w n n n, bin .max w n n n,
   bin .min w q o o, bin .min w o q o, bin .max w q o o, bin .max w o q o, bin .min w q q q, bin .max w q q q,
   bin .min w (n + i) q (n + i), bin .min w o (o + 1) o, bin .max w o (o + 1) (o + 1),
   bin .min w (n + o) (n + o + 1) (n + o + 1), bin .max w (n + o) (n + o + 1) (n + o), bin .min w i o o,
   bin .max w (n + i) o o, bin .min w n 1 n, bin .max w 0 (n + 1) 0,
   una .abs w n 0, una .abs w (n + o) o, una .abs w o o, una .abs w (n + i) i, una .abs w q q, una .abs w (n + 1) 1]

def rawBits (w : Width) : List Row :=
  let i := pinf w; let q := qnan w; let n := minus w
  [is .totalEq w [0, 0] true, is .totalEq w [0, n] false, is .totalEq w [q, q] true, is .totalEq w [q, i] false,
   is .totalEq w [one w, one w] true, is .totalEq w [one w, one w + 1] false] ++
  [0, n, 1, one w, i, n + i, q].map (fun a => ⟨.toBits, w, [.float w a], .val (.bits w.bits a)⟩) ++
  [(0, 0), (n, n), (one w, one w), (i, i), (n + i, n + i), (q, q), (i + 1, q), (n + q, q), (n + i + 1, q),
   (n + n - 1, q)].map (fun (a, b) => ⟨.fromBits, w, [.bits w.bits a], .val (.float w b)⟩) ++
  [Width.f16, .f32, .f64].flatMap fun v =>
    [to v w 0 0, to v w (minus v) n, to v w (pinf v) i, to v w (minus v + pinf v) (n + i), to v w (qnan v) q,
     to v w (one v) (one w)]

def opTable : List Row :=
  quotients ++ remainders ++ roots ++ wholes ++ casts ++ fromInts ++ toInts ++
    [Width.f16, .f32, .f64].flatMap fun w => quotientLimits w ++ remainderLimits w ++ rootLimits w ++
      wholeLimits w ++ extremes w ++ rawBits w

theorem opTable_size : opTable.length = 908 := by decide +kernel
theorem opTable_holds : opTable.all Row.holds = true := by decide +kernel

/-! ## What is no call -/

/-- A wrong number of arguments, a float of another width, another type, a NaN that is not canonical,
too many bits, and an integer outside `Int`. -/
def illTyped : List (Width × Op × List Val) := [
  (.f32, .add, [.float .f32 0]), (.f32, .neg, [.float .f32 0, .float .f32 0]), (.f32, .nan, [.float .f32 0]),
  (.f32, .sqrt, []), (.f32, .add, [.float .f32 0, .float .f64 0]), (.f32, .add, [.float .f64 0, .float .f64 0]),
  (.f16, .toInt, [.float .f32 0]), (.f32, .lt, [.float .f32 0, .int 0]), (.f32, .toBits, [.bits 32 0]),
  (.f32, .fromBits, [.float .f32 0]), (.f32, .fromBits, [.bits 16 0]), (.f32, .fromBits, [.int 0]),
  (.f32, .fromBits, [.bits 32 0x100000000]), (.f32, .fromInt, [.bits 32 0]), (.f32, .fromInt, [.float .f32 0]),
  (.f64, .fromInt, [.int (2 ^ 63)]), (.f64, .fromInt, [.int (-2 ^ 63 - 1)]), (.f32, .isNaN, [.bool true]),
  (.f32, .isNaN, [.float .f32 0xFFC00000]), (.f16, .max, [.float .f16 0x7C01, .float .f16 0]),
  (.f16, .abs, [.float .f16 0x10000]), (.f32, .cast .f64, [.float .f64 0])]

theorem illTyped_gaps : illTyped.all (fun (w, o, as) => decide (eval w o as = .gap o)) = true := by decide +kernel

/-! ## Order -/

/-- The order of Rust on the words, from below zero to NaN, is that of the values. -/
theorem order_rows : [Width.f16, .f32, .f64].all (fun w =>
    let line := [minus w + pinf w, minus w + one w + 1, minus w + one w, minus w + 1, minus w, 0, 1, one w,
      one w + 1, pinf w, qnan w]
    line.zipIdx.all fun (a, i) => line.zipIdx.all fun (b, j) =>
      decide (totalCmp w a b = ncmp i j) && decide (V.cmp (toV w a) (toV w b) = ncmp i j)) = true := by
  decide +kernel

/-- Floats inside a tuple, a variant and a sequence are ordered as in the engine, and a set keeps both
zeros and one NaN. -/
theorem nested_rows :
    let f (b : Nat) : E := .float .f32 b
    let n := 0x80000000; let q := 0x7FC00000
    E.cmp (.con 0 [f n, .int 9]) (.con 0 [f 0, .int 1]) = .lt ∧
    V.cmp (E.con 0 [f n, .int 9]).toV (E.con 0 [f 0, .int 1]).toV = .lt ∧
    E.cmp (.con 1 [f n]) (.con 0 [f q]) = .gt ∧ E.cmp (.list [f q]) (.list [f 0, f 0]) = .lt ∧
    E.cmp (.list [f 0, f q]) (.list [f 0, f 0x7F800000]) = .gt ∧
    V.cmp (E.list [f 0, f q]).toV (E.list [f 0, f 0x7F800000]).toV = .gt ∧
    toSet ([q, 0, 0xBF800000, n, q, 0].map (toV .f32)) = [0xBF800000, n, 0, q].map (toV .f32) ∧
    find (toV .f32 n) [pairOf (toV .f32 0) (.int 1)] = none ∧
    find (toV .f32 q) [pairOf (toV .f32 q) (.int 1)] = some (.int 1) := by decide +kernel

end F0.V11.Ieee
