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
    "UseImports.Path": ("imported", "below", "The qualified imported bound accepts 0 and 1 but rejects 2."),
    "flag.experimental-struct-lets": ("destructure", "extracted", "A struct let reads the reachable field at 0, 1 and the failing 2."),
    "Item.Struct": ("quotes", "invoiced", "At 0 the error skips division. At 1 the quote costs 1 plus 2. At 2 the two stored fields swap values."),
    "Item.Impl": ("quotes", "applied", "The discount method supplies the spread base for 0 and 1. At 2 the discount exceeds the price and returns None."),
    "derived-field": ("quotes", "recomputed", "Updating the fee recomputes the total from 3 to 4. The jump raises it to 5."),
    "SelfMode.Move": ("quotes", "charged", "The method takes the quote by value. Increasing its fee by 0 or 1 stays within 2. Adding 2 raises it to 3."),
    "SelfMode.Borrow": ("quotes", "affordable", "Two reads borrow the same quote. Only the jump puts price plus fee above the budget of 2."),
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
