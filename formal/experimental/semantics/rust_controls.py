"""Check the Rust engine's outcome on every semantics fixture against a checked-in record.

Usage: python3 -B rust_controls.py SPOCK            check every fixture
       python3 -B rust_controls.py SPOCK --record   rewrite fixtures/rust_outcomes.json

`SPOCK` is the `spock` binary. Each model's outcome is reduced to its kind and the part the
Lean controls rely on: the distinct state count for `ok`, the failing predicate for an
invariant, the length of a counterexample trace, and the message for an error. The record is
reviewed by hand when it changes; the effects pilot's entries are the Rust half of its
controls (`SemEffectControls`, `SemEffectLink`).
"""
import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FIXTURES = HERE / "fixtures"
RECORD = FIXTURES / "rust_outcomes.json"


def outcome(line: dict) -> dict:
    o = line["outcome"]
    got = {"kind": o["kind"]}
    if o["kind"] == "ok":
        got["distinct"] = line.get("distinct")
    elif "name" in o:
        got["name"] = o["name"]
    if o["kind"] != "ok" and line.get("trace"):
        got["trace"] = len(line["trace"])
    if "message" in o:
        got["message"] = o["message"]
    return got


def run(spock: str, path: Path) -> dict:
    proc = subprocess.run([spock, "check", path.name, "--json"], cwd=FIXTURES,
                          capture_output=True, text=True, timeout=600)
    models = {}
    for raw in proc.stdout.splitlines():
        try:
            line = json.loads(raw)
        except json.JSONDecodeError:
            continue
        if isinstance(line, dict) and "outcome" in line:
            models[line["model"]] = outcome(line)
    return models


def main() -> int:
    if len(sys.argv) < 2:
        print(__doc__, file=sys.stderr)
        return 2
    spock, record = sys.argv[1], sys.argv[2:] == ["--record"]
    seen = {p.name: run(spock, p) for p in sorted(FIXTURES.glob("*.spock"))}
    if record:
        RECORD.write_text(json.dumps(seen, indent=1, sort_keys=True) + "\n")
        return 0
    want = json.loads(RECORD.read_text())
    bad = False
    for name in sorted(set(want) | set(seen)):
        if want.get(name) != seen.get(name):
            print(f"rust_controls: {name}: recorded {want.get(name)}, now {seen.get(name)}", file=sys.stderr)
            bad = True
    if not bad:
        print(f"rust_controls: {len(seen)} fixtures as recorded")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
