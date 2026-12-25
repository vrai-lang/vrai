"""Run from the repository root with the verdicts workflow's binaries.

spock computes every declared constant and range bound before it explores, and refuses a model
where one has no value or is outside its declared type, whether or not the model reads it. The
translator must give no verdict on such a model: it rejects it.
"""
import json
import os
from pathlib import Path
import subprocess
import tempfile
import unittest

import elabdiff as diff

PIPELINE = Path(os.getenv("PIPELINE", "formal/Pipeline/.lake/build/bin/pipeline")).resolve()
BIN = Path(os.getenv("SPOCK_BIN_DIR", "spock/target/release")).resolve()


def program(decls: str, fields: str, values: str) -> str:
    return f"""const MN: Int = -9223372036854775807 - 1;
{decls}
struct State {{
    {fields},
}}

impl State {{
    action init() -> State {{
        State {{ {values} }}
    }}

    action next(self) -> State {{
        self
    }}

    fn safe(self) -> Bool {{
        true
    }}
}}

model m {{
    init = State::init;
    next = State::next;
    invariants = [State::safe];
    deadlock = false;
}}
"""


def shapes(bound: str) -> dict[str, str]:
    """Declarations over the range type `bound` with no value of it anywhere in a state."""
    return {
        "empty_set": program("", f"x: Set<{bound}>", "x: {}"),
        "empty_seq": program("", f"x: Seq<{bound}>", "x: []"),
        "empty_map": program("", f"x: Map<{bound}, Bool>", "x: {}"),
        "empty_set_beside_a_used_one": program(
            "", f"x: Set<0..1>,\n    y: Set<{bound}>", "x: {}, y: {}"),
        "none_option": program("", f"x: Option<{bound}>", "x: None"),
        "other_variant": program(f"type V = | A {{ y: {bound} }} | B", "x: V", "x: V::B"),
        "unused_alias": program(f"type N = {bound};", "x: Int", "x: 0"),
        "unused_struct": program(f"struct Spare {{ y: {bound} }}", "x: Int", "x: 0"),
        "unused_parameter": program(f"fn never(a: {bound}) -> Bool {{ true }}", "x: Int", "x: 0"),
    }


def constant(decls: str) -> str:
    """A declaration that nothing reads."""
    return program(decls, "x: Int", "x: 0")


# A second file, for a constant of a struct type that the model's file does not declare.
TYPES = "struct Msg { v: 0..=1 }\n"


def imported(v: int) -> str:
    return constant(f"use types;\nconst C: types::Msg = types::Msg {{ v: {v} }};")


# spock refuses each of these.
REFUSED = {
    **shapes("0..=(MN - 1)"),
    "overflow": constant("const C: Int = 9223372036854775807 + 1;"),
    "division_by_zero": constant("const C: Int = 1 / 0;"),
    "through_a_function": constant("fn down(a: Int) -> Int { a - 1 }\nconst C: Int = down(MN);"),
    "negative_nat": constant("const C: Nat = 0 - 1;"),
    "negative_nat_in_a_set": constant("const C: Set<Nat> = {0 - 1};"),
    "outside_its_range": constant("const C: 0..3 = 5;"),
    "outside_a_range_beside_nat": constant("const C: (Nat, 0..3) = (0, 5);"),
    "outside_an_imported_range": imported(5),
}
# The same declarations with values: spock checks each, and the translator still answers.
ACCEPTED = {
    **shapes("0..=3"),
    "good_constants": constant(
        "fn down(a: Int) -> Int { a - 1 }\nconst C: Int = down(3);\nconst D: Nat = C;\n"
        "const E: Set<Nat> = {0, D};\nconst F: 0..3 = 2;\nconst G: Set<Int> = 0..=(C + 1);"),
    "good_range_beside_nat": constant("const C: (Nat, 0..3) = (0, 2);"),
    "good_imported_range": imported(1),
}
# The property reports read a model for themselves, so each must refuse it too.
PROPS = ("--experimental-obligations", "--experimental-fairness-views")
# Each refused model, with an accepted one of the same kind.
CONTROL = {
    "division_by_zero": "good_constants",
    "empty_set": "empty_set",
    "outside_its_range": "good_constants",
}


class DeclaredValues(unittest.TestCase):
    def test_a_declaration_without_a_value_gets_no_verdict(self):
        sources = {f"refused_{name}": source for name, source in REFUSED.items()}
        sources |= {f"accepted_{name}": source for name, source in ACCEPTED.items()}
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            (work / "types.spock").write_text(TYPES)
            for name, source in sources.items():
                (work / f"{name}.spock").write_text(source)
            diff.dump_graphs(BIN / "examples/ast_dump", work / "graphs",
                             [f"{name}.spock" for name in sources], work)

            def spock(name):
                got = subprocess.run(
                    [BIN / "spock", "check", "--json", "--no-cache", "--workers", "1",
                     "--model", "m", work / f"{name}.spock"],
                    capture_output=True, text=True, timeout=600)
                return json.loads(got.stdout)["outcome"]["kind"]

            def translator(name):
                got = subprocess.run(
                    [PIPELINE, "verdict", work / "graphs" / f"{name}.json", "m"],
                    capture_output=True, text=True, timeout=600)
                # A crash prints no line, and must not read as a rejection.
                self.assertTrue(got.stdout.strip(), f"{name}: {got.stderr}")
                line = json.loads(got.stdout.splitlines()[-1])
                return "rejected" if "rejected" in line else line.get("verdict")

            for name in sources:
                with self.subTest(name=name):
                    want = ("error", "rejected") if name.startswith("refused_") else ("ok", "safe")
                    self.assertEqual((spock(name), translator(name)), want)

            def props(flag, name):
                got = subprocess.run(
                    [PIPELINE, "props", flag, work / "graphs" / f"{name}.json", "m"],
                    capture_output=True, text=True, timeout=600)
                self.assertTrue(got.stdout.strip(), f"{name}: {got.stderr}")
                return got.returncode, got.stdout

            for flag in PROPS:
                for case in CONTROL:
                    with self.subTest(flag=flag, case=case):
                        code, out = props(flag, f"refused_{case}")
                        self.assertEqual(code, 1, out)
                        self.assertRegex(out, "has no value|outside its declared type")
                        code, out = props(flag, f"accepted_{CONTROL[case]}")
                        self.assertEqual(code, 0, out)


if __name__ == "__main__":
    unittest.main()
