"""New fixed-instance pairs. The collector receives only entry and model."""
from pathlib import Path

from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "BinaryOp.Mul": ("values", "square", "Squaring 0 and 1 preserves them. Squaring 2 gives 4."),
    "BinaryOp.Div": ("values", "half", "Integer halves of 0 and 1 are zero. The half of 2 is one."),
    "BinaryOp.Rem": ("values", "residue", "0 and 1 equal their residues modulo two. 2 has residue zero."),
    "BinaryOp.Add": ("integer_ops", "incremented", "Adding one gives 1 or 2 on the toggle and 3 after the jump."),
    "BinaryOp.Sub": ("integer_ops", "remaining", "The remaining allowance goes negative only at 2."),
    "UnaryOp.Neg": ("integer_ops", "negated", "Negation takes 2 below the lower bound of -1."),
    "int-min-literal": ("integer_ops", "minimum", "The minimum Int has room for one increment before crossing the bound."),
    "BinaryOp.Eq": ("comparison_ops", "equal", "Only 2 equals the forbidden value."),
    "BinaryOp.Ne": ("comparison_ops", "distinct", "Only the jump reaches the excluded value."),
    "BinaryOp.Ge": ("comparison_ops", "at_least", "The ceiling equals the toggle maximum and lies below 2."),
    "BinaryOp.Gt": ("comparison_ops", "above", "The ceiling of 2 is greater than 0 and 1 but equals the jump destination."),
    "BinaryOp.Le": ("comparison_ops", "at_most", "The inclusive upper bound admits 1 and excludes 2."),
    "BinaryOp.Lt": ("comparison_ops", "below_two", "The strict upper bound excludes 2."),
    "BinaryOp.And": ("boolean_ops", "both", "At 0 the left test fails, at 1 the right fails and at 2 both hold."),
    "BinaryOp.Or": ("boolean_ops", "either", "Each toggle state satisfies a different arm. Neither holds at 2."),
    "BinaryOp.Implies": ("boolean_ops", "implied", "The antecedent holds at 1 and 2. Only 1 satisfies the consequent."),
    "UnaryOp.Not": ("boolean_ops", "excluded", "Negation excludes the jump destination."),
    "BinaryOp.Concat": ("set_and_seq_ops", "joined", "The appended element at index one exceeds the bound only at 2."),
    "BinaryOp.Diff": ("set_and_seq_ops", "difference", "Removing the reached number preserves 2 until the jump."),
    "BinaryOp.Intersect": ("set_and_seq_ops", "intersection", "Only the singleton containing 2 has empty intersection."),
    "BinaryOp.Union": ("set_and_seq_ops", "united", "Union adds a new element only at 2."),
    "BinaryOp.Subset": ("set_and_seq_ops", "included", "The left set is first a proper subset, then equal. At 2 it has an extra element."),
    "BinaryOp.In": ("set_and_seq_ops", "member", "Both toggle states are members. The jump destination is absent."),
    "BinaryOp.Xor": ("bit_ops", "flipped", "Flipping the low bit swaps 0 and 1 but turns 2 into 3."),
    "BinaryOp.Shl": ("bit_ops", "shift_left", "The shifted toggle values are 0 and 2. The jump yields 4."),
    "BinaryOp.Shr": ("bit_ops", "shift_right", "Shifting right clears 1 but leaves 2 shifted to 1."),
    "inferred-bitvec-set": ("bit_ops", "inferred", "The probe fixes the width of both unsuffixed members. The set excludes 2."),
    "try-in-expression": ("try_ops", "propagated", "The addition receives both successful payloads. At 2 the error returns before addition."),
    "try-option": ("try_ops", "optional", "Both toggle values flow through the binding. At 2 the function returns None."),
    "Given.Const": ("given_const", "configured", "The supplied constant sets the imported upper bound to 1."),
    "Given.Type": ("given_type", "typed", "The supplied type lets the imported identity carry each reached integer into the comparison."),
    "Item.Use": ("single", "selected", "The imported item supplies the only ceiling in scope. It excludes 2."),
    "UseImports.Glob": ("glob", "opened", "The wildcard brings the ceiling into scope. Only 2 exceeds it."),
    "UseImports.List": ("listed", "listed_bound", "The explicit list binds the ceiling to top. Only 2 exceeds it."),
    "renamed-module": ("renamed", "qualified", "The bound is reached through the module alias. It excludes 2."),
    "transitive-import": ("indirect", "indirect_bound", "The predicate in the first import reads the ceiling from the second import. Only 2 exceeds it."),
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


# Expected source closure for each importing fixture, checked against both dumpers.
IMPORTS = {
    HERE / "imported.spock": ("bounds",),
    HERE / "given_const.spock": ("threshold",),
    HERE / "given_type.spock": ("identity",),
    HERE / "single.spock": ("limits",),
    HERE / "glob.spock": ("limits",),
    HERE / "listed.spock": ("limits",),
    HERE / "renamed.spock": ("limits",),
    HERE / "indirect.spock": ("bridge", "limits"),
}


def files(entry):
    return [entry, *(str(HERE / (stem + ".spock")) for stem in IMPORTS.get(Path(entry), ()))]
