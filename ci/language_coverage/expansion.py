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
    "AnyBody.Arms": ("choices", "literal_arms", "The second arm yields 1 or 2 alongside the reset to 0."),
    "AnyBody.Block": ("choices", "block_choice", "The block computes a candidate and rejects it when it exceeds the cap."),
    "ExprKind.Random": ("draw", "drawn", "Safety checks both possible draws. Only the larger domain includes 2."),
    "Step.Any": ("choices", "nested_choice", "The inner choice can reach 2 even though the outer reset stays safe."),
    "Step.OneOf": ("choices", "picked", "The action binds either endpoint of the set before updating the state."),
    "any.bound": ("choices", "sum_limit", "Two binders can sum to 2 only when both can choose 1."),
    "any.nonliteral": ("choices", "computed_arm", "The computed arm subtracts the current value from the cap. The other arm resets to 0."),
    "Step.Bind": ("actions", "composed", "The first action produces a temporary 3. The continuation subtracts 2 or 1 before yielding."),
    "Step.If": ("actions", "selected_arm", "The zero branch sets the cap and the other branch resets to 0."),
    "Step.Match": ("actions", "matched_step", "The zero arm passes the cap to a step and the fallback resets to 0."),
    "Step.Yield": ("actions", "returned", "The final record alternates 0 with the cap."),
    "Stmt.Let": ("actions", "stored", "The second local uses the first to compute the successor modulo the domain size."),
    "Step.Stop": ("guards", "stopped", "A false guard stops the jump to 2 without suppressing the enabled toggle."),
    "Stmt.Require": ("guards", "required", "The guard discards choices above the cap before yielding."),
    "Stmt.RequireLet": ("guards", "unpacked", "A rejected tuple blocks the step. A matching tuple binds the value written to the state."),
    "guard.implies": ("guards", "implied", "Only 2 needs permission. A false antecedent admits 0 and 1."),
    "guard.or": ("guards", "disjoined", "Zero bypasses division. The right disjunct admits 2 only when the cap reaches 2."),
    "guarded-require": ("guards", "scoped_guard", "The guard computes the remaining allowance in a local scope. Only the larger cap permits 2."),
    "free-action-call": ("free_action", "delegated", "A free action receives the current state and cap and returns their difference."),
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
