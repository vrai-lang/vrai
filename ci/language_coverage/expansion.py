"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "ExprKind.BitVec": ("fixed", "offset", "Adding the signed minimum to 0 and 1 gives at most -127. At 2 the sum is -126."),
    "PatternKind.BitVec": ("fixed", "endpoints", "The signed patterns match -128 and -127. At 2 the value -126 falls through."),
    "FloatOp.Abs": ("float_math", "float_magnitude",
        "Both -1 and 1 have magnitude one. The jump gives magnitude three."),
    "FloatOp.Add": ("float_math", "half_sum",
        "At 2048 adding one in half precision rounds back to 2048. Adding two changes the sum."),
    "FloatOp.Sub": ("float_math", "float_difference",
        "Subtracting 0 or 1 leaves a positive difference. Subtracting 2 yields negative one half."),
    "FloatOp.Mul": ("float_math", "half_product",
        "The first two products fit, including 65504. The third overflows half precision to infinity."),
    "FloatOp.Div": ("float_math", "reciprocal",
        "The reciprocals of 2 and 1 fit the bound. Dividing by positive zero gives positive infinity."),
    "FloatOp.Rem": ("float_math", "signed_residue",
        "The remainders of -5 and -4 are negative. At -3 the remainder is negative zero."),
    "FloatOp.Neg": ("float_math", "float_negation",
        "Negating -1 and zero gives one and negative zero. Negating one gives -1."),
    "FloatOp.Min": ("float_math", "float_minimum",
        "The minimum with negative zero is negative zero even on a tie with positive zero. At 2 the minimum is -1."),
    "FloatOp.Max": ("float_math", "float_maximum",
        "The maximum with positive zero wins the tie with negative zero. At 2 the maximum is one."),
    "FloatOp.Ceil": ("float_math", "float_ceiling",
        "Rounding upward takes negative one half and zero to zero. Positive one half becomes one."),
    "FloatOp.Floor": ("float_math", "float_floor",
        "Both -1 and negative one half round down to -1. The jump reaches zero."),
    "FloatOp.Round": ("float_math", "float_even",
        "The tie at 2.5 rounds to the even value two. The jump reaches three."),
    "FloatOp.Trunc": ("float_math", "float_truncate",
        "Truncating negative one half gives negative zero. The jump yields negative one."),
    "FloatOp.Sqrt": ("float_math", "float_root",
        "The roots of one and zero are finite. A negative argument produces NaN."),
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
