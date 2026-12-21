"""Development controls for free declarations, headers and the policy boundary."""
from itertools import permutations
import json
from pathlib import Path
import re
import subprocess
import sys

from graphs import sample, update


def header_cases() -> dict[str, str]:
    bare = sample(update("0"))
    cases = {
        "owner" + name: re.sub(r"\bS\b", name, bare)
        for name in ("Self", "Bool", "Int", "Nat", "Map", "Set", "Seq", "Option")
    }
    prefix, entries = bare.split("model probe { ")
    keys = entries.removesuffix("; }\n").split("; ")
    for settings in (keys, [*keys, "deadlock = true"]):
        for i, order in enumerate(permutations(settings)):
            body = "; ".join(order) + ";"
            cases[f"order{len(settings)}_{i}"] = prefix + "model probe { " + body + " }\n"
    return cases


def call_cases() -> dict[str, str]:
    helpers = """fn first(x: Int, y: Int) -> Int { x }
fn second(x: Int, y: Int) -> Int { y }"""

    def run(before: str, expr: str) -> str:
        body = before + " let got = " + expr + "; " + update("got")
        return sample(body, helpers=helpers).replace("x: 0, y: 0", "x: 7, y: 1")

    overflow = "9223372036854775807 + live"
    strict = f"first(0, {overflow})"
    live = "let live = self.y;"
    local = "let x = self.x;"
    return {
        "laterActual": run(local, "second(0, x)"),
        "nestedActual": run(local, "second(3, second(0, x))"),
        "restoreSlot": run(local, "first(x, second(0, x))"),
        "unusedFault": run(live, strict),
        "maskedGuard": run("require self.x == 0; " + live, strict),
        "maskedBranch": run(live, f"first(0, if live == 1 {{ 2 }} else {{ {overflow} }})"),
    }


# Development example. Same conditional text, formal and let-local arms.
FAN = """struct Controller { load: 0..=5, speed: 0..=9, }

impl Controller {
    action init() -> Controller { Controller { load: 1, speed: 0 } }
    action next(self) -> Controller {
        let setting = adjust(self.load);
        Controller { speed: setting, load: 5 - self.load }
    }
    fn within_limit(self) -> Bool { self.speed < 9 }
}

fn base(quiet: Bool) -> Int {
    let low = 1;
    let high = 6;
    let value = if quiet { low } else { high };
    value
}

fn choose_speed(quiet: Bool, low: Int, high: Int) -> Int {
    let value = if quiet { low } else { high };
    value
}

fn adjust(load: Int) -> Int {
    let quiet = load < 3;
    let baseline = base(quiet);
    choose_speed(quiet, baseline, baseline + 1)
}

model fan {
    init = Controller::init;
    next = Controller::next;
    invariants = [Controller::within_limit];
    deadlock = true;
}
"""


def programs() -> dict[str, str]:
    lower = "fn lower(x: Int, limit: Int) -> Int { if x < limit { x } else { limit } }"
    cap = "fn cap(x: Int) -> Int { lower(x, 2) }"
    chain = lower + "\n" + cap
    action = "let x = self.x; " + update("cap(x)")

    def before(early: str, late: str = "") -> str:
        return sample(action, helpers=early).replace("model probe", late + "\nmodel probe")

    flags = """struct S { p: Bool, q: Bool, }
impl S {
    action init() -> S { S { p: true, q: false } }
    action next(self) -> S { S { q: self.p, p: !self.q } }
    fn inv(self) -> Bool { !self.p }
}
model probe { init = S::init; next = S::next; invariants = [S::inv]; deadlock = false; }
"""
    ranged = sample(update("self.x"), "self.x < 2").replace("x: Int, y: Int", "x: 0..=1, y: 0..=2")
    # Keep all request and range sites fixed. Only the last setting differs.
    explicit = ranged.replace("[S::inv];", "[S::inv]; deadlock = true;")
    return {
        **header_cases(),
        **call_cases(),
        "fan": FAN,
        "implFirst": before("", chain),
        "implMiddle": before(lower, cap),
        "implLast": before(chain),
        "forward": before(cap, lower),
        "selfCycle": before("fn cap(x: Int) -> Int { cap(x) }"),
        "mutual": before("fn a(x: Int) -> Int { cap(x) }\nfn cap(x: Int) -> Int { a(x) }"),
        "capture": before("fn cap(other: Int) -> Int { x }"),
        "receiver": before("fn cap(x: Int) -> Int { self.x }"),
        "duplicate": before("fn cap(x: Int, x: Int) -> Int { x }").replace("cap(x)", "cap(x, x)"),
        "disabled": flags,
        "enabled": flags.replace("deadlock = false", "deadlock = true"),
        "defaultFlags": flags.replace(" deadlock = false;", ""),
        "defaultRanges": ranged,
        "enabledRanges": explicit,
        "disabledRanges": explicit.replace("deadlock = true", "deadlock = false"),
    }


def export(install: Path, out: Path) -> None:
    cases = programs()
    for key, source in cases.items():
        root = out / key
        root.mkdir()
        (root / "probe.spock").write_text(source)
        graph = subprocess.run([install / "surface_ast_dump", "probe.spock"], cwd=root,
                               capture_output=True, check=True).stdout
        if not json.loads(graph).get("files"):
            raise ValueError(key)
        (root / "graph.json").write_bytes(graph)
    print(f"Exported {len(cases)} schedule, header and profile controls")


if __name__ == "__main__":
    export(Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve())
