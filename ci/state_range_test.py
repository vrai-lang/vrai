"""Run from the repository root with the verdicts workflow's binaries.

spock checks every range in a state's declared type. The translator's verdict must find the same
violations: with `Nat` beside the range in a compound type, and in a struct of an imported file.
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

# `TOP` is 1 here and 9 in the model's file: the field's bound is the one of this file.
TYPES = """const TOP: Int = 1;
struct Msg { v: 0..=1 }
struct Named { v: 0..=TOP }
"""


def program(decls: str, ty: str, value: str, step: str = "self") -> str:
    return f"""{decls}
struct State {{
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


IMPORT = "use types;\nconst TOP: Int = 9;"

# Each shape, with the part that holds the range written as `{}`.
SHAPES = {
    "nat_tuple": ("", "(Nat, 0..=3)", "(0, {})"),
    "nat_set": ("", "Set<(Nat, 0..=3)>", "{{(0, {})}}"),
    "nat_map_value": ("", "Map<Nat, 0..=3>", "{{0 -> {}}}"),
    "nat_map_key": ("", "Map<0..=3, Nat>", "{{{} -> 0}}"),
    "nat_option": ("", "Option<(Nat, 0..=3)>", "Some((0, {}))"),
    "nat_seq": ("", "Seq<(Nat, 0..=3)>", "[(0, {})]"),
}
IMPORTED = {
    "imported_struct": (IMPORT, "types::Msg", "types::Msg {{ v: {} }}"),
    "imported_struct_in_set": (IMPORT, "Set<types::Msg>", "{{types::Msg {{ v: {} }}}}"),
    "imported_bound_name": (IMPORT, "types::Named", "types::Named {{ v: {} }}"),
}


def cases() -> dict[str, tuple[str, tuple[str, str]]]:
    """Each model, with spock's outcome and the translator's verdict."""
    out = {}
    for name, (decls, ty, value) in (SHAPES | IMPORTED).items():
        out[f"outside_{name}"] = (program(decls, ty, value.format(5)), ("invariant", "unsafe"))
        out[f"inside_{name}"] = (program(decls, ty, value.format(1)), ("ok", "safe"))
    up = "State {{ x: (0, if self.x.1 < {0} {{ self.x.1 + 1 }} else {{ self.x.1 }}) }}"
    out["outside_after_a_step"] = (
        program("", "(Nat, 0..=3)", "(0, 2)", up.format(5)), ("invariant", "unsafe"))
    out["inside_after_a_step"] = (
        program("", "(Nat, 0..=3)", "(0, 2)", up.format(3)), ("ok", "safe"))
    return out


class StateRange(unittest.TestCase):
    def test_a_state_outside_a_range_of_its_type_is_unsafe(self):
        models = cases()
        with tempfile.TemporaryDirectory() as work:
            work = Path(work)
            (work / "types.spock").write_text(TYPES)
            for name, (source, _) in models.items():
                (work / f"{name}.spock").write_text(source)
            diff.dump_graphs(BIN / "examples/ast_dump", work / "graphs",
                             [f"{name}.spock" for name in models], work)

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
                # A crash prints no line, and must not read as a verdict.
                self.assertTrue(got.stdout.strip(), f"{name}: {got.stderr}")
                line = json.loads(got.stdout.splitlines()[-1])
                return line.get("verdict", line)

            for name, (_, want) in models.items():
                with self.subTest(name=name):
                    self.assertEqual((spock(name), translator(name)), want)


if __name__ == "__main__":
    unittest.main()
