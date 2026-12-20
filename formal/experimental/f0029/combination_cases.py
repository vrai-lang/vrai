"""Installed auto regressions for atom-domain actions and generic calls."""

import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

from cohort_packet import verify_report
from driver_cases import check, expect


GENERIC = """struct Pair<T> { item: T }
impl<U> Pair<U> {
    fn first(a: U, b: U) -> U { a }
}
"""


def meter(*, local: bool = True, generic: bool = True,
          before: str = "", after: str = "") -> str:
    count, delta = "self.count + 1", "self.delta - 1"
    if generic:
        count = f"Pair::<Nat>::first({count}, 0)"
        delta = f"Pair::<Int>::first({delta}, 0)"
    statements = "require !self.used[p];"
    if local:
        statements = f"""let busy = self.used[p];
        let available = !busy;
        {before}require available;
        {after}let amount = {count};
        let change = {delta};
        require amount + change == 0;"""
        count, delta = "amount", "change"
    return f"""type Lane;
{GENERIC if generic else ""}struct Meter {{ used: Map<Lane, Bool>, count: Nat, delta: Int }}
impl Meter {{
    action init() -> Meter {{ Meter {{ used: {{ i -> false for i: Lane }}, count: 0, delta: 0 }} }}
    action advance(self, p: Lane) -> Meter {{
        {statements}
        Meter {{ used: self.used.update(p, true), count: {count}, delta: {delta} }}
    }}
    action next(self) -> Meter {{ any p: Lane {{ self.advance(p) }} }}
    fn balanced(self) -> Bool {{ self.count + self.delta == 0 && self.count <= 2 }}
    fn limited(self) -> Bool {{ self.count <= 1 }}
}}
""" + "".join(f"""model {model} {{
    type Lane = {{east, west}};
    init = Meter::init;
    next = Meter::next;
    invariants = [Meter::{predicate}];
    deadlock = false;
}}
""" for model, predicate in [("safe", "balanced"), ("broken", "limited")])


def fixtures(root: Path) -> dict[str, Path]:
    # Only the terminal state has delta = -2. At -1 one lane is still enabled.
    zero = "let unused = 1 / (self.delta + 2); "
    cases = {
        "locals": meter(generic=False),
        "generic": meter(local=False),
        "combined": meter(),
        "disabled": meter(after=zero),
        "early": meter(before=zero),
        "enabled": meter(after="let unused = 1 / (self.delta + 1); "),
    }
    # first ignores its second parameter. The actual must still fit Nat.
    cases["narrow"] = cases["combined"].replace(
        "Pair::<Nat>::first(self.count + 1, 0)", "Pair::<Nat>::first(self.count + 1, self.count - 1)")
    for prefix, source in [("", cases["combined"]), ("plain_", cases["locals"])]:
        cases[prefix + "constant"] = (
            "const START: Int;\n" + source
            .replace("delta: 0", "delta: START")
            .replace("    init =", "    const START = 0;\n    init =")
        )
        cases[prefix + "assumption"] = (
            source.replace("impl Meter", "fn allowed() -> Bool { true }\nimpl Meter")
            .replace("    invariants =", "    assumptions = [allowed];\n    invariants =")
        )
    paths = {}
    for key, contents in cases.items():
        path = root / f"{key}.spock"
        path.write_text(contents)
        paths[key] = path
    return paths


def run(cli: Path, root: Path) -> None:
    paths = fixtures(root)
    for key in ("generic", "locals", "combined", "disabled", "plain_constant", "plain_assumption"):
        result = check(cli, paths[key], "safe", 0)
        verify_report(result)
        expect(result["evidence"]["method"], "finite_closure")
        expect(len(result["artifact"]["evidence"]["closure"]["states"]), 4)

    source = paths["combined"]
    broken = check(cli, source, "broken", 1)
    verify_report(broken)
    expect(broken["evidence"]["claims"][0]["status"], "refuted")
    failure = broken["artifact"]["evidence"]["failure"]
    expect(failure["reason"]["invariant"], dict(owner="Meter", member="limited", occurrence=0, slot=0))
    expect(len(failure["trace"]), 3)
    witness = root / "broken.json"
    witness.write_text(json.dumps(broken["artifact"]))
    replay = check(cli, source, "broken", 1, "--witness", str(witness))
    verify_report(replay)
    expect(replay["strategy"], "replay")
    expect(replay["evidence"]["conclusion"], broken["evidence"]["conclusion"])

    for key, length in (("early", 3), ("enabled", 2), ("narrow", 1)):
        result = check(cli, paths[key], "safe", 1)
        verify_report(result)
        expect(result["evidence"]["conclusion"]["failure"], "stepFault")
        expect(len(result["artifact"]["evidence"]["failure"]["trace"]), length)
    for key in ("constant", "assumption"):
        result = check(cli, paths[key], "safe", 15)
        expect(result["evidence"]["conclusion"]["status"], "unsupported")
        expect(result["evidence"]["conclusion"]["reason"], "F0029.Machine.Stop.declarations")


if __name__ == "__main__":
    with TemporaryDirectory(dir="/private/tmp") as work:
        run(Path(sys.argv[1]).resolve(), Path(work).resolve())
