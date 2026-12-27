"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "FloatType.F8": ("float_widths", "fp8_limit",
        "The values 416 and 448 are finite. At 480 the eight-bit format overflows to NaN."),
    "FloatType.F16": ("float_widths", "half_precision",
        "Half precision rounds 2049 to the even endpoint 2048. The jump reaches 2050 exactly."),
    "FloatType.F32": ("float_widths", "single_precision",
        "Single precision rounds 16777217 down to 16777216 but preserves 16777218."),
    "FloatType.F64": ("float_widths", "double_precision",
        "Double precision rounds the first integer above 2^53 down. The next integer remains distinct."),
    "FloatOp.Cast": ("float_widths", "narrow_float",
        "Narrowing 17 rounds to 16. Widening preserves that result and the distinct 18."),
    "FloatOp.FromBits": ("float_widths", "decode_half",
        "Half-precision patterns 31746 and 31745 canonicalize to NaN. The jump clears the fraction and produces infinity."),
    "FloatOp.ToBits": ("float_widths", "zero_sign",
        "Multiplying -3 and -1 by zero sets the sign bit. At 2 the product is positive zero with all bits clear."),
    "FloatOp.FromInt": ("float_widths", "direct_rounding",
        "One step below and at the midpoint above 2^54 round down. The next integer rounds up directly, but would double-round down via f64."),
    "FloatOp.ToInt": ("float_widths", "truncate_float",
        "Conversion truncates zero and negative one half to zero. Negative one stays negative."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "ExprKind.BitVec": ("fixed", "offset", "Adding the signed minimum to 0 and 1 gives at most -127. At 2 the sum is -126."),
    "PatternKind.BitVec": ("fixed", "endpoints", "The signed patterns match -128 and -127. At 2 the value -126 falls through."),
    "PatternKind.Int": ("values", "matched", "0 and 1 match distinct integer arms. 2 falls through."),
    "Type.Tuple": ("values", "paired", "Destructuring (n, 1) orders the fields at 0 and 1 but reverses them at 2."),
    "ExprKind.Rational": ("decimal", "discounted", "Adding -0.5 to 0 and 1 gives at most one half. At 2 the sum is three halves."),
    "RationalOp.Mul": ("decimal", "scaled", "The rate 1.25e-1 is exactly one eighth. Multiplying by 2 exceeds the bound."),
    "ArithMode.Wrapping": ("byte", "wraps", "254 plus two wraps to zero. From 253 the same addition yields 255."),
    "UseImports.Path": ("imported", "below", "The qualified imported bound accepts 0 and 1 but rejects 2."),
    "flag.experimental-struct-lets": ("destructure", "extracted", "A struct let reads the reachable field at 0, 1 and the failing 2."),
    "fair.visits": ("visits", "visits", "Weak fairness forces visits to 0 and 1. The jump cycle visits only 0 and 2."),
    "constrained.fair.visits": ("visits", "bounded", "The constraint excludes the jump to 2. The admitted toggle visits 1. The broken cycle alternates between 0 and -1."),
}


def additions():
    return {key: tuple((str(HERE / (stem + ".spock")), name + suffix) for suffix in ("_ok", "_bad"))
            for key, (stem, name, _) in EXERCISES.items()}


def files(entry):
    paths = [entry]
    if entry == str(HERE / "imported.spock"):
        paths.append(str(HERE / "bounds.spock"))
    return paths
