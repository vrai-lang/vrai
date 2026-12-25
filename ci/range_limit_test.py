"""Run from the repository root with the verdicts workflow's binaries.

The translator refuses to list a range, or a set built from sets, past the limit, where listing
it would take all the machine's memory: no verdict, an error that says so. The limit is spock's
MAX_ELEMENTS, 2^24.
"""
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import elabdiff as diff

PIPELINE = Path(os.getenv("PIPELINE", "formal/Pipeline/.lake/build/bin/pipeline")).resolve()
BIN = Path(os.getenv("SPOCK_BIN_DIR", "spock/target/release")).resolve()
LIMIT, MAX = 2**24, 2**63 - 1


def program(ty: str, value: int, safe: str, decls: str = "", step: str = "self") -> str:
    return f"""{decls}struct State {{
    x: {ty},
}}

impl State {{
    action init() -> State {{
        State {{ x: {value} }}
    }}

    action next(self) -> State {{
        {step}
    }}

    fn safe(self) -> Bool {{
        {safe}
    }}
}}

model m {{
    init = State::init;
    next = State::next;
    invariants = [State::safe];
    deadlock = false;
}}
"""


def type_bound(last: int) -> str:
    return program(f"0..={last}", 0, "true")


def expression(last: int) -> str:
    """The bound is a state variable, so it is known only while the model is evaluated. A
    quantifier needs the elements, so it lists the range."""
    return program("Int", last, "all i in 0..=self.x { i >= 0 }")


# The smallest range past the limit goes first. Listing it is slow but small, so a translator
# without the limit fails there, before it is given one that would exhaust the machine.
FIRST = ("type_bound_one_past", type_bound(LIMIT))
LONG = {
    "type_bound_max": type_bound(MAX),
    "expression_one_past": expression(LIMIT),
    "expression_max": expression(MAX),
    "both_ends": program(f"{-MAX - 1}..={MAX}", 0, "true"),
}
LEAST = f"(-{MAX} - 1)"
SHORT = {
    "type_bound_short": type_bound(99_999),
    "expression_short": expression(99_999),
    # The ends of the `Int` range: nothing from the greatest to the least, one from the least.
    "reversed_ends": program("Int", MAX, f"all i in self.x..={LEAST} {{ false }}"),
    "least_alone": program("Int", MAX, f"exists i in {LEAST}..={LEAST} {{ i < 0 }}"),
}
# Membership is two comparisons with the bounds, so no length of range is too long for it.
UNLISTED = ("membership_max", program("Int", MAX, "0 in (0..=self.x)"))

# A set built from sets, by the size of the state variable that makes it: (safe, short, past).
# Each range in them is within the limit, and each `past` is at or just past the smallest size
# that is refused, but for the two unions, whose two parts must pass it together.
BUILT = {
    "subsets": ("{} in (0..self.x).subsets()", 10, 21),
    "maps": ("maps(0..self.x, {true, false}).len() > 0", 10, 20),
    "union": ("{0..self.x, 1..self.x + 1}.flatten().len() > 0", 1000, 2**23 + 1),
    "two_binders": ("{a * 5000 + b for a in 0..self.x, b in 0..4097}.len() > 0", 10, 4096),
    "map_of_sets": ("{i -> 0..self.x for i in 0..self.x}.len() > 0", 100, 4097),
    "binary_union": ("((0..self.x) | (self.x..self.x * 2)).len() > 0", 1000, 2**23 + 1),
    "concatenation": ("double([0], self.x).len() > 0", 10, 25),
    "choices": ("true", 10, 4097),
}
DECLS = {"concatenation": """fn double(s: Seq<Int>, n: Int) -> Seq<Int> {
    if n == 0 { s } else { double(s ++ s, n - 1) }
}
"""}
# Choices inside choices: every pair is a successor, though all are the same state.
STEPS = {"choices": "any a in 0..self.x { any b in 0..self.x { self } }"}


class RangeLimit(unittest.TestCase):
    def check(self, short: dict[str, str], first: dict[str, str], long: dict[str, str],
              unlisted: dict[str, str]):
        """The short ones are safe; then each of the others is refused, the first ones first;
        then the ones that list nothing are safe."""
        sources = {**short, **first, **long, **unlisted}
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            for name, source in sources.items():
                (work / f"{name}.spock").write_text(source)
            diff.dump_graphs(BIN / "examples/ast_dump", work / "graphs",
                             [f"{name}.spock" for name in sources], work)

            def run(name):
                return subprocess.run(
                    [PIPELINE, "verdict", work / "graphs" / f"{name}.json", "m"],
                    capture_output=True, text=True, timeout=600)

            def refused(name):
                got = run(name)
                self.assertEqual((got.returncode, got.stdout), (1, ""), f"{name}: {got.stderr}")
                self.assertIn("has more elements than pipeline lists (16777216)", got.stderr, name)

            def safe(name):
                got = run(name)
                self.assertEqual(got.returncode, 0, f"{name}: {got.stderr}")
                self.assertEqual(diff.last_json(got).get("verdict"), "safe", name)

            for name in short:
                safe(name)
            for name in first:
                refused(name)
            for name in long:
                with self.subTest(name=name):
                    refused(name)
            for name in unlisted:
                safe(name)

    def test_a_range_too_long_to_list_gets_an_error_and_no_verdict(self):
        self.check(SHORT, dict([FIRST]), LONG, dict([UNLISTED]))

    def test_a_set_built_from_sets_past_the_limit_gets_an_error_and_no_verdict(self):
        def model(name, size):
            return program("Int", size, BUILT[name][0], DECLS.get(name, ""), STEPS.get(name, "self"))

        short = {f"short_{name}": model(name, small) for name, (_, small, _) in BUILT.items()}
        past = {name: model(name, large) for name, (_, _, large) in BUILT.items()}
        self.check(short, {}, past, {})


if __name__ == "__main__":
    unittest.main()
