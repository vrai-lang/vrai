"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Temporal.Eventually": ("linear", "arrives", "The toggle reaches 1 after one change. The jump cycle never reaches 1."),
    "Temporal.LeadsTo": ("linear", "responds", "Each visit to 0 triggers a response at 1. The jump cycle repeats the trigger without a response."),
    "Temporal.All": ("linear", "exchanges", "Both directions 0 to 1 and 1 to 0 must respond. On the jump cycle the instance for 0 fails."),
    "Temporal.Always": ("linear", "returns", "Every suffix of the toggle reaches 1. The jump cycle has no such suffix."),
    "Temporal.Implies": ("linear", "conditional", "The toggle never triggers the obligation. The jump to 2 triggers it without ever reaching 1."),
    "Temporal.And": ("linear", "both", "Both cycles start at 0. Only the toggle also reaches 1."),
    "Temporal.Not": ("linear", "avoids", "The toggle avoids 2 forever. The first jump reaches 2."),
    "Temporal.Or": ("linear", "either", "The toggle satisfies the right alternative alone. The jump cycle satisfies neither."),
    "Temporal.Any": ("linear", "odd", "The toggle supplies the witness 0 by reaching 1. The jump cycle visits neither 1 nor 3."),
    "Temporal.State": ("linear", "starts", "The initial state must be 0. Starting at 1 fails even though the next state is 0."),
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
