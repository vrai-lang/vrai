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
    "UseImports.Path": ("imported", "below", "The qualified imported bound accepts 0 and 1 but rejects 2."),
    "flag.experimental-struct-lets": ("destructure", "extracted", "A struct let reads the reachable field at 0, 1 and the failing 2."),
    "fair.visits": ("visits", "visits", "Weak fairness forces visits to 0 and 1. The jump cycle visits only 0 and 2."),
    "constrained.fair.visits": ("visits", "bounded", "The constraint excludes the jump to 2. The admitted toggle visits 1. The broken cycle alternates between 0 and -1."),
    # Types
    "Type.Bool": ("scalars", "boolean", "Only 1 is odd. At 2 the positive and odd flags differ."),
    "Type.Int": ("scalars", "signed_delta", "The signed difference from 1 moves from negative to zero or to positive."),
    "Type.Nat": ("scalars", "natural", "Doubling the natural stock yields 0 or 2 on the toggle and 4 after the jump."),
    "Type.BitVec": ("scalars", "byte_order", "The unsigned byte reaches 127 on the toggle and crosses the high bit on the jump."),
    "Type.Float": ("scalars", "rounded", "At 2^24 adding 1 rounds back to the even f32 value. Adding 2 reaches its successor."),
    "Type.Rational": ("scalars", "thirds", "One third is below one half. Two thirds exceed it."),
    "Type.Char": ("scalars", "letter", "The two accepted characters spell OK. The jump produces X."),
    "Type.String": ("scalars", "header", "The first character of OK and ON is O. The jump reverses ON."),
    "Type.Seq": ("containers", "first", "The first element falls from 1 to 0 or to -1. The second stays nonnegative."),
    "Type.Set": ("containers", "members", "The toggle duplicates one member. The jump introduces a third."),
    "Type.Map": ("containers", "lookup", "The false key holds the moving score. Only at 2 does it exceed the true key."),
    "Option": ("containers", "optional", "None and Some(1) pass. The jump exposes the payload of Some(2)."),
    "Result": ("containers", "response", "The toggle returns a retryable error after success. The jump returns a permanent error."),
    "Payload.None": ("type_payloads", "empty_payload", "Idle and Busy pass. The jump reaches the distinct nullary constructor Failed."),
    "Payload.Named": ("type_payloads", "named_payload", "Reading and limit are supplied in reverse declaration order. Only the jump exceeds the limit."),
    "Payload.Positional": ("type_payloads", "positional_payload", "The first payload slot starts below the second. A jump puts it above."),
    "TypeDef.Variant": ("type_payloads", "distinct", "The accepted variant values differ in tag. The jump preserves the second tag but changes its payload."),
    "Type.Range": ("domains", "inclusive", "An inclusive range contains its upper endpoint 1 and excludes 2."),
    "TypeExprKind.Range": ("domains", "exclusive", "The exclusive upper bound is a named constant. The jump lands exactly on it."),
    "TypeExprKind.Tuple": ("domains", "mixed", "Destructuring the mixed pair gives an empty flag at 0 and a size of 1 or 2 otherwise."),
}


def additions():
    return {key: tuple((str(HERE / (stem + ".spock")), name + suffix) for suffix in ("_ok", "_bad"))
            for key, (stem, name, _) in EXERCISES.items()}


def files(entry):
    paths = [entry]
    if entry == str(HERE / "imported.spock"):
        paths.append(str(HERE / "bounds.spock"))
    return paths
