"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Item.Const": ("values", "permitted", "The declared ceiling accepts both 0 and 1 but rejects 2."),
    "ExprKind.If": ("values", "branch", "The toggle uses both arms. At 2 the nonzero arm fails."),
    "Builtin.Elements": ("sequences", "distinct_values", "The distinct entries cover the interval at 0 and 1. At 2 the middle value is absent."),
    "Builtin.Head": ("sequences", "front", "The first entry stays below 2 on the toggle. The jump puts 2 at the front."),
    "Builtin.Push": ("sequences", "append_value", "The appended value agrees with its parity until the jump appends 2."),
    "Builtin.Slice": ("sequences", "middle", "Only the middle entry is in the slice. At 2 it differs from its parity."),
    "Builtin.Tail": ("sequences", "remaining", "Dropping the first entry leaves the parity and 5 until the jump leaves 2 and 5."),
    "seq.is_empty": ("sequences", "empty_prefix", "The empty prefix at 0 and nonempty prefix at 1 match parity. At 2 the prefix is nonempty."),
    "seq.len": ("sequences", "prefix_length", "The toggle selects zero or one entry. The jump selects both."),
    "seq.update": ("sequences", "replace_value", "Replacing index 1 preserves 4 and writes the parity until the jump writes 2."),
    "method.seq.count": ("sequences", "one_large", "Only 4 qualifies until the jump also qualifies 2."),
    "method.seq.filter": ("sequences", "keep_large", "Filtering keeps 4 and 5 in order. The jump retains an extra 2 between them."),
    "method.seq.find": ("sequences", "first_large", "The first match moves from 4 to 2 after the jump."),
    "method.seq.flat_map": ("sequences", "expand_entries", "Each entry expands in place. At 2 the last output is 3 instead of 1."),
    "Builtin.RangeSet": ("intervals", "closed_interval", "Both endpoints cover the closed interval until 2 introduces an interior value."),
    "Builtin.RangeSetExcl": ("intervals", "open_end", "Excluding the endpoint yields zero or one element on the toggle and two on the jump."),
    "Builtin.Maps": ("intervals", "assignments", "There is one assignment on no keys, two on one key and four on two keys."),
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
