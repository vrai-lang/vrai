"""New fixed-instance pairs. The collector receives only entry and model."""
from cases import HERE

# Stable ID, file stem, source predicate, source dependence.
EXERCISES = {
    "Domain.In": ("quantified_domains", "member", "The set contains witnesses for 0 and 1 but none for 2."),
    "Domain.Seq": ("quantified_domains", "repeated", "Counting both occurrences gives 0 or 2 on the toggle and 4 on the jump."),
    "Domain.Type": ("quantified_domains", "typed", "Both Boolean values are needed to cover the toggle. Neither gives 2."),
    "Quant.All": ("quantified_domains", "universal", "Both pairs sum to 1. At 2 the universal bound fails."),
    "Quant.Exists": ("quantified_domains", "witness", "A different tuple witnesses each toggle state. No tuple starts with 2."),
    "Quant.Choose": ("quantified_domains", "chosen", "Each state has one choice. Only the choice at 2 breaks the bound."),
    "Quant.Sum": ("quantified_domains", "total", "The sum is 0 or 3 on the toggle and 6 after the jump."),
    "ExprKind.Index": ("collections", "indexed", "Only index 2 selects false. All three indices are in bounds."),
    "ExprKind.Seq": ("collections", "ordered", "Only the jump produces the forbidden ordered pair."),
    "ExprKind.Set": ("collections", "dedup", "Inserting 0 or 1 leaves the set unchanged. Inserting 2 adds an element."),
    "ExprKind.Map": ("collections", "table", "The map swaps 0 and 1 but fixes 2."),
    "ExprKind.SeqOf": ("collections", "sequence", "The last repeated element maps to 1 or 2 on the toggle and 3 after the jump."),
    "ExprKind.SetOf": ("collections", "image", "The tuple sums include 0 and 1 but exclude 2."),
    "filtered-comprehension": ("collections", "filtered", "Filtering leaves two elements at 0, one at 1 and none at 2."),
    "PathStep.Index": ("collections", "updated", "The indexed update clears slot 2 only on the jump."),
    "ExprKind.SelfValue": ("records", "receiver", "The whole receiver equals the forbidden state only at 2."),
    "ExprKind.Field": ("records", "selected", "The right field exceeds the left only at 2."),
    "ExprKind.Struct": ("records", "built", "Only the record built at 2 equals the forbidden record."),
    "ExprKind.Tuple": ("records", "tupled", "The first tuple component reaches 2 only on the jump."),
    "ExprKind.Component": ("records", "component", "Reading component 1 gives 0 or 1 on the toggle and 2 on the jump."),
    "shorthand": ("records", "shortened", "The shorthand field reads the local value, which is negative only at 2."),
    "spread": ("records", "preserved", "The spread preserves the left field. Only 2 exceeds the new right field."),
    "PathStep.Field": ("records", "replaced", "Updating the left field breaks the ordering only at 2."),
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
