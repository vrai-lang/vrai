"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "PastFormula.Once": ("history_pairs", "seen_before", "At 2 the path through 1 remembers readiness. The path through 3 has never been ready."),
    "PastFormula.Historically": ("history_pairs", "clean_prefix", "State 2 is safe on both paths. Only the path through 3 has an earlier unsafe state."),
    "PastFormula.Since": ("history_pairs", "unbroken", "From 0 through 1 to 2 every later state is safe. Passing through 3 interrupts the interval."),
    "PastFormula.PrevDistinct": ("history_pairs", "last_change", "After reaching 2, repeated 2s keep the last distinct state. It must be 1, not 3."),
    "PastFormula.Previously": ("history_pairs", "preceded", "The first 2 follows a safe 1 or an unsafe 3. Later stutters at 2 follow a safe 2."),
    "PastFormula.WeakPreviously": ("history_pairs", "initial_or_safe", "The initial state has no predecessor. The first 2 on the broken path follows unsafe 3."),
    "PastFormula.Implies": ("history_pairs", "after_start", "The implication holds while no 3 has occurred. Reaching 3 triggers it outside the initial state."),
    "PastFormula.Not": ("history_pairs", "excluded", "The path through 1 never sees 3. On the other path the negated history becomes false at 3."),
    "PastFormula.And": ("history_pairs", "both_seen", "Both paths remember 0 at state 2. The path through 3 lacks the second witness, 1."),
    "PastFormula.Or": ("history_pairs", "alternative", "The path through 1 has seen readiness. At 2 after 3 neither alternative holds."),
    "PastFormula.State": ("history_pairs", "direct", "The atom reads the current state. At 2 after 3 the history is true but the current test is false."),
    "within.deadline": ("history_pairs", "on_time", "A step to 1 meets the deadline. A change to 3 consumes the allowance before readiness."),
    "bounded.leads_to": ("history_pairs", "respond_again", "The trigger is reached after startup. The route from 1 directly to 2 meets the bound. A detour through 3 is late."),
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
