"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "option-qualified-some": ("variants", "qualified_value", "The qualified constructor carries 0 and 1 unchanged. At 2 its payload differs from the parity."),
    "method.option.is_none": ("variants", "missing_value", "Only 1 is absent. The jump returns a value at the nonzero input 2."),
    "method.option.unwrap_or": ("variants", "default_value", "The toggle returns 0 or the computed default 5. The jump returns 2."),
    "method.option.map": ("variants", "mapped_value", "Mapping adds 4 at 0 and preserves absence at 1. At 2 the payload becomes 6."),
    "method.option.filter": ("variants", "filtered_value", "The filter drops 1 and keeps 0. At 2 it keeps 2 while the expected payload is 0."),
    "method.option.and_then": ("variants", "chained_value", "At 0 the callback returns None. At 1 the receiver is absent. At 2 the callback returns 3."),
    "method.result.is_ok": ("variants", "successful", "The toggle succeeds only at 0. The jump also succeeds at 2."),
    "method.result.is_err": ("variants", "failed", "The toggle fails at 1. The jump succeeds at the nonzero input 2."),
    "method.result.unwrap_or": ("variants", "fallback", "Success returns 0 and the error selects 5. The jump returns 2."),
    "method.result.map": ("variants", "mapped_success", "Mapping adds 4 on success and preserves the error at 1. The jump produces Ok(6)."),
    "method.result.map_err": ("variants", "mapped_error", "Mapping preserves success at 0 and converts error 1 to 5. Error 2 becomes 6."),
    "method.result.and_then": ("variants", "chained_attempt", "At 0 the callback fails with 1. At 1 the original error survives. At 2 the callback succeeds."),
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
