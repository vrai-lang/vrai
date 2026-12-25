"""Run from the repository root with the verdicts workflow's binaries.

The translator refuses a range too long to list, where listing it would take all the machine's
memory: no verdict, an error that says so. The limit is spock's MAX_ELEMENTS, 2^24.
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


def program(ty: str, value: int, safe: str) -> str:
    return f"""struct State {{
    x: {ty},
}}

impl State {{
    action init() -> State {{
        State {{ x: {value} }}
    }}

    action next(self) -> State {{
        self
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
SHORT = {"type_bound_short": type_bound(99_999), "expression_short": expression(99_999)}
# Membership is two comparisons with the bounds, so no length of range is too long for it.
UNLISTED = ("membership_max", program("Int", MAX, "0 in (0..=self.x)"))


class RangeLimit(unittest.TestCase):
    def test_a_range_too_long_to_list_gets_an_error_and_no_verdict(self):
        sources = {FIRST[0]: FIRST[1], **LONG, **SHORT, UNLISTED[0]: UNLISTED[1]}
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

            for name in SHORT:
                safe(name)
            refused(FIRST[0])
            for name in LONG:
                with self.subTest(name=name):
                    refused(name)
            safe(UNLISTED[0])


if __name__ == "__main__":
    unittest.main()
