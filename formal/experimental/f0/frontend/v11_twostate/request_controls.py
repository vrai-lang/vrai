"""Rust agreement and controls against a wrong source, wrong occurrence and incomplete product."""
import json
import subprocess
import sys
from pathlib import Path

from request import request
from run import CLOCK, HERE, ROOT, Lane

PAIR = "ci/language_pairs/last/two_state.spock"
EDGES = str((HERE / "controls/request_edges.spock").relative_to(ROOT))


def main() -> None:
    lane = Lane(sys.argv[1:5])
    spock = Path(sys.argv[5]).resolve()
    lane.library()

    def check(entry: str, model: str, failure: tuple[str, str] | None, decision: str, sibling: str = "") -> None:
        proc = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                              cwd=ROOT, capture_output=True, text=True, timeout=120)
        report = json.loads(proc.stdout)
        want = {"kind": failure[0], "name": f"State::{failure[1]}"} if failure else {"kind": "ok"}
        # Not `assert`: PYTHONOPTIMIZE removes it.
        if not (proc.returncode == int(bool(failure)) and report["outcome"] == want and not report["unchecked"]):
            raise AssertionError(report)
        found = request(lane, lane.out / model, entry, model)
        if found != [decision, 'omitted [["properties",2]]' if sibling else "omitted []",
                     f'open ["{sibling}"]' if sibling else "open []"]:
            raise AssertionError((model, found))
        print(model, *found, flush=True)

    check(PAIR, "unit_steps_ok", None, "holds 2.0")
    check(PAIR, "unit_steps_bad", ("step_property", "unit_steps"), "refuted 2.0")
    check(EDGES, "sibling", None, "holds 2.0 2.1")
    check(EDGES, "missed", ("property", "visits"), "refuted 2.1", "2.0")
    check(EDGES, "branching", None, "holds 2.1", "2.0")
    check(EDGES, "stutter", ("property", "advances"), "refuted 2.1", "2.0")
    check(EDGES, "closing", ("step_property", "increases"), "refuted 2.1", "2.0")
    check(CLOCK, "live", None, "holds 3.0 3.1")

    code, errors = lane.compile(lane.out, "Edges", (HERE / "V11TwoEdges.lean").read_text())
    if code:
        raise RuntimeError(errors)
    print("checked changed edge, missing self arcs, swapped occurrence, stutter and closing edge")


if __name__ == "__main__":
    main()
