"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "ExprKind.Bool": ("expressions", "truth", "The jump selects the false literal. Both toggle states select true."),
    "ExprKind.Block": ("expressions", "scoped", "The nested block yields 2 and 4 on the toggle and 6 on the jump."),
    "ExprKind.Call": ("expressions", "called", "The function returns 1 and 0 on the toggle and -1 at 2."),
    "ExprKind.Const": ("expressions", "constant", "Only 2 reaches the excluded constant limit."),
    "ExprKind.Local": ("expressions", "local_value", "The second local reads the first and reaches 4 only at 2."),
    "ExprKind.Path": ("expressions", "qualified", "The qualified paths name distinct levels until the jump selects High."),
    "ExprKind.Method": ("expressions", "method_call", "The receiver method returns a negative balance only at 2."),
    "ExprKind.Enabled": ("expressions", "available", "The guard enables advance at 0 and 1 and disables it at 2."),
    "ExprKind.Char": ("expressions", "character", "Only the jump selects the uppercase character."),
    "ExprKind.Str": ("expressions", "string_value", "Only the jump drops the accent."),
    "ExprKind.Ctor": ("patterns", "constructed", "The constructor payload is 2 only after the jump."),
    "ExprKind.Match": ("patterns", "branched", "A literal and a guarded arm accept the toggle. The jump falls through."),
    "Pattern.Bind": ("patterns", "bound", "The arm binds the input and rejects 2 through the bound value."),
    "Pattern.Ctor": ("patterns", "variant", "Only the jump matches the empty constructor."),
    "Pattern.Struct": ("patterns", "destructured", "The renamed field binding reads 2 only on the jump."),
    "PatternKind.Bool": ("patterns", "boolean_arm", "Only the jump matches the true arm."),
    "PatternKind.Named": ("patterns", "named", "The named fields appear in reverse order. Only at 2 does the value exceed the key."),
    "PatternKind.Or": ("patterns", "alternative", "Each alternative is needed for one toggle state. Neither admits 2."),
    "PatternKind.Path": ("patterns", "path_arm", "Only the jump selects the qualified High arm."),
    "PatternKind.Positional": ("patterns", "positional", "The positional payload exceeds 1 only on the jump."),
    "PatternKind.Tuple": ("patterns", "unpacked", "The second component exceeds the first only on the jump."),
    "PatternKind.Wild": ("patterns", "fallback", "The wildcard catches 2 after the two explicit arms miss."),
    "ExprKind.Closure": ("captured_closure", "captured", "The closure captures the state. At 2 neither element passes the filter."),
    "ExprKind.Try": ("propagation", "propagated", "The two toggle values propagate as Some. At 2 the early return propagates None."),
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
