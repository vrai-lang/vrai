"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "BvOp.Not": ("bitwise", "complement",
        "Complementing -128 and -127 gives 127 and 126. At 2 both the i8 and u64 complements fall below their bounds."),
    "BitOp.And": ("bitwise", "masked",
        "Only 2 sets the selected bit."),
    "BitOp.Or": ("bitwise", "filled",
        "Setting the low bit gives 1 for 0 and 1, but 3 for 2."),
    "BitOp.Xor": ("bitwise", "flipped",
        "Flipping the low bit exchanges 0 and 1 and takes 2 to 3."),
    "BitOp.Shl": ("bitwise", "discarded",
        "Left shift drops the high bit of 128 and 129. Shifting 130 leaves 4."),
    "BitOp.Shr": ("bitwise", "extended",
        "An arithmetic shift of -4 or -3 gives -2. Shifting -2 gives -1."),
    "BitOp.WrappingShl": ("bitwise", "reduced",
        "Count 17 reduces to 1 at width 16, taking 0 and 1 to 0 and 2, but 2 to 4."),
    "BitOp.WrappingShr": ("bitwise", "negative_count",
        "The raw count 249 reduces to 1. Both negative operands shift to -1, while 0 stays zero."),
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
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
