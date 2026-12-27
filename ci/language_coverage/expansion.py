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
    "PatternKind.Int": ("values", "matched", "0 and 1 match distinct integer arms. 2 falls through."),
    "Type.Tuple": ("values", "paired", "Destructuring (n, 1) orders the fields at 0 and 1 but reverses them at 2."),
    "ExprKind.Rational": ("decimal", "discounted", "Adding -0.5 to 0 and 1 gives at most one half. At 2 the sum is three halves."),
    "RationalOp.Mul": ("decimal", "scaled", "The rate 1.25e-1 is exactly one eighth. Multiplying by 2 exceeds the bound."),
    "ArithMode.Wrapping": ("byte", "wraps", "254 plus two wraps to zero. From 253 the same addition yields 255."),
    "FloatOp.Eq": ("float_order", "float_zero",
        "Negative zero and positive zero each equal zero. The jump gives one."),
    "FloatOp.Ne": ("float_order", "float_unequal",
        "NaN and zero each differ from one. The jump reaches the square root of one."),
    "FloatOp.TotalEq": ("float_order", "same_bits",
        "Positive operands give positive zero. Multiplying -1 by zero produces a distinct negative zero."),
    "FloatOp.Ge": ("float_order", "float_nonnegative",
        "Positive zero meets the negative-zero bound by equality. Negative one falls below it."),
    "FloatOp.Gt": ("float_order", "float_positive",
        "Two and one are positive. The jump reaches zero and fails strict comparison."),
    "FloatOp.Le": ("float_order", "float_nonpositive",
        "The comparison admits -1 and zero and rejects one."),
    "FloatOp.Lt": ("float_order", "float_strict",
        "The toggle stays below two. Equality breaks the strict bound."),
    "FloatOp.Nan": ("float_order", "canonical_nan",
        "The square roots of -3 and -1 both match the NaN constructor. The root of one does not."),
    "FloatOp.Inf": ("float_order", "positive_infinity",
        "The first two values are finite. The jump reaches infinity."),
    "FloatOp.NegInf": ("float_order", "negative_infinity",
        "Negative finite quotients exceed negative infinity. At zero the quotient equals it."),
    "FloatOp.IsFinite": ("float_order", "finite_inverse",
        "Both nonzero denominators give finite quotients. Division by zero produces infinity."),
    "FloatOp.IsInfinite": ("float_order", "infinite_product",
        "Products of 120000 and 90000 overflow half precision. The jump gives the finite product 60000."),
    "FloatOp.IsNan": ("float_order", "invalid_root",
        "Negative inputs have NaN roots. The jump reaches zero with a defined root."),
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
