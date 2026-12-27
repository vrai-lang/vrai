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
    "TextOp.CharCode": ("unicode", "scalar_code", "The codes for a and b are 97 and 98. The jump selects é with code 233."),
    "TextOp.CharFromCode": ("unicode", "from_code", "Codes 97 and 98 select a and b. Code 99 gives c while the jump expects é."),
    "TextOp.CharIsAscii": ("unicode", "ascii_letter", "The toggle selects ASCII letters. The jump selects é."),
    "TextOp.CharLenUtf8": ("unicode", "single_byte", "ASCII letters use one byte. The jump selects a two-byte scalar."),
    "TextOp.CharToString": ("unicode", "as_string", "The scalar becomes a or b on the toggle. At 2 it becomes é."),
    "TextOp.Ge": ("unicode", "at_least", "The comparison includes equality at b. The jump selects the larger é."),
    "TextOp.Gt": ("unicode", "greater_than", "The letter c follows a and b and precedes é."),
    "TextOp.Le": ("unicode", "at_most", "The empty string precedes é and equality is allowed. The jump appends a suffix."),
    "TextOp.Lt": ("unicode", "precedes", "The toggle selects strict prefixes. The jump selects the full string."),
    "TextOp.StrByteLen": ("unicode", "byte_length", "The empty string and é fit in two bytes. The jump adds a third byte."),
    "TextOp.StrBytes": ("unicode", "encoded", "The toggle yields no bytes or the UTF-8 encoding of é. The jump appends byte 97."),
    "TextOp.StrChars": ("unicode", "scalars", "The toggle yields no scalars or just é. The jump adds a second scalar."),
    "TextOp.StrConcat": ("unicode", "joined", "Appending the mark after the jump gives éa! instead of é!."),
    "TextOp.StrContains": ("unicode", "substring", "Only the jump introduces the substring a."),
    "TextOp.StrEndsWith": ("unicode", "suffix", "The empty string lacks the suffix and é has it. At 2 the last scalar is a."),
    "TextOp.StrFromChars": ("unicode", "from_scalars", "The toggle constructs éa and éb. The jump constructs éé."),
    "TextOp.StrIndex": ("unicode", "indexed", "Scalar index 1 follows a two-byte character. Index 2 gives b instead of a."),
    "TextOp.StrLen": ("unicode", "scalar_length", "The toggle yields zero or one scalar despite the two-byte é. The jump adds a second scalar."),
    "TextOp.StrSlice": ("unicode", "scalar_prefix", "The prefix is empty or just é on the toggle. The jump includes a as well."),
    "TextOp.StrStartsWith": ("unicode", "prefix", "Only 1 has the prefix on the toggle. The jump also starts with é."),
    "string.is_empty": ("unicode", "empty_word", "The empty string and é match the parity test. At 2 the string remains nonempty."),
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
