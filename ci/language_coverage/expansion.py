"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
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
    "ArithMode.Checked": ("arithmetic", "checked_sum",
        "The checked sums 253 and 254 fit below 255. The last representable sum breaks the strict bound."),
    "ArithMode.Saturating": ("arithmetic", "ceiling",
        "Adding one to 255 clamps and adding one to 254 reaches 255 exactly. The sum at 253 falls short."),
    "ArithOp.Add": ("arithmetic", "signed_sum",
        "The sums at 127 and 126 wrap below zero. The sum at 125 fits and stays positive."),
    "ArithOp.Sub": ("arithmetic", "floor_byte",
        "Subtracting one at 0 clamps to zero and at 1 reaches zero. At 2 it leaves one."),
    "ArithOp.Mul": ("arithmetic", "low_product",
        "Doubling 128 and 129 wraps to 0 and 2. Doubling 130 wraps to 4."),
    "DivRemOp.Div": ("arithmetic", "quotient",
        "Division truncates -5 and -4 toward -2, while -3 gives -1."),
    "DivRemOp.Rem": ("arithmetic", "remainder",
        "Remainders of -2 and -1 retain the negative sign. The remainder of 0 is zero."),
    "BvOp.Neg": ("arithmetic", "opposite",
        "Negation gives -127 and -126 before the jump reaches -125."),
    "BvOp.ToInt": ("arithmetic", "sign_extend",
        "Conversion preserves -128 and -127. The converted value -126 exceeds the bound."),
    "BvOp.Cast": ("arithmetic", "narrow",
        "The unsigned values 125 and 126 narrow below the signed maximum. The jump reaches it."),
    "BvOp.Lt": ("arithmetic", "below_zero",
        "Signed comparison puts -2 and -1 below zero and excludes equality."),
    "BvOp.Le": ("arithmetic", "at_most",
        "The unsigned comparison includes 254 and excludes 255."),
    "BvOp.Gt": ("arithmetic", "above_zero",
        "The descending values 2 and 1 are positive. The jump reaches equality."),
    "BvOp.Ge": ("arithmetic", "at_least",
        "Unsigned order includes 129 and 128 and excludes 127."),
    "IntWidth.W8": ("widths", "byte_limit",
        "At eight bits 0 and 1 wrap to 254 and 255 on subtracting two. The jump yields 0."),
    "IntWidth.W16": ("widths", "short_limit",
        "Sixteen bits discard the carry when doubling 32768 and 32769. The jump leaves 4."),
    "IntWidth.W32": ("widths", "word_limit",
        "The first two sums reach the signed 32-bit maximum by clamping and exactly. The third is one short."),
    "IntWidth.W64": ("widths", "wide_limit",
        "The full unsigned products exceed signed 128-bit range. Their low 64 bits are 1, 4 and 9."),
    "Signedness.Signed": ("widths", "signed_floor",
        "The signed floor is -128 for the first two differences. The third is -127."),
    "Signedness.Unsigned": ("widths", "unsigned_high",
        "Logical right shift takes 128 and 129 to 64. The jump reaches 130 and gives 65."),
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
