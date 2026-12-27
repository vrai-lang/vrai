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
    "RationalOp.Abs": ("fractions", "magnitude", "The magnitude reaches one half on the toggle and one on the jump."),
    "RationalOp.Add": ("fractions", "surcharge", "Adding one half gives one half or three halves on the toggle and five halves on the jump."),
    "RationalOp.Ceil": ("fractions", "upper_integer", "One half and one both round up to one. Three halves rounds up to two."),
    "RationalOp.Den": ("fractions", "reduced_denominator", "The first two fractions reduce to integers. Two thirds retains denominator 3."),
    "RationalOp.Div": ("fractions", "shared", "Division by two yields at most one half until the jump yields one."),
    "RationalOp.Floor": ("fractions", "lower_integer", "Negative one half and negative one round down to negative one. Negative three halves rounds down to negative two."),
    "RationalOp.FromInt": ("fractions", "from_integer", "The converted integers 0 and 1 are below three halves. The integer 2 exceeds it."),
    "RationalOp.Ge": ("fractions", "minimum_balance", "One meets the bound at 0 and at equality. It falls short at 2."),
    "RationalOp.Gt": ("fractions", "above_cost", "Three halves exceeds 0 and 1 but falls below 2."),
    "RationalOp.IsInt": ("fractions", "whole_share", "Two and one are integers. Two thirds is fractional."),
    "RationalOp.Le": ("fractions", "maximum_cost", "The toggle stays at or below one, including equality. The jump exceeds one."),
    "RationalOp.Lt": ("fractions", "below_limit", "Zero and one are below three halves. Two exceeds three halves."),
    "RationalOp.Neg": ("fractions", "opposite", "Negation gives zero or negative one half until the jump gives negative one."),
    "RationalOp.New": ("fractions", "fraction", "The constructed fraction is zero or one half until two halves make one."),
    "RationalOp.Num": ("fractions", "reduced_numerator", "The reduced numerators are 0 and 1 on the toggle. Four sixths reduces to two thirds."),
    "RationalOp.Round": ("fractions", "nearest", "The negative half tie rounds to negative one. Negative three halves rounds to negative two."),
    "RationalOp.Sub": ("fractions", "debit", "The balance stays at least one half until a debit of 2 leaves negative one half."),
    "RationalOp.Trunc": ("fractions", "toward_zero", "Negative one half truncates to zero. The jump produces negative one."),
    "int.to_nat": ("fractions", "natural_value", "Converting the integer preserves both toggle values and the failing 2."),
    "int.to_rational": ("fractions", "integer_rate", "Converting the integer to a rational preserves the bound until the jump to 2."),
    "nat.to_rational": ("fractions", "natural_rate", "The natural amount converts to zero or one on the toggle and two on the jump."),
    "range.to_nat": ("bounded_values", "bounded_natural", "The bounded local converts to a natural. Only its upper endpoint 2 breaks the bound."),
    "range.to_rational": ("bounded_values", "bounded_rate", "The bounded local converts to a rational. Only its upper endpoint 2 exceeds one."),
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
