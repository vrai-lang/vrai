"""Test only. Compare every proved occurrence, including ones after a failure."""
from __future__ import annotations

import json
from pathlib import Path
import subprocess
import sys

from automatic import MODULES, decide
from run import ROOT, lane
from selection_controls import COHORT, local


def run(binary: Path, entry: str, model: str) -> subprocess.CompletedProcess[str]:
    return subprocess.run([binary, entry, model], cwd=ROOT, capture_output=True,
                          text=True, timeout=60)


def observations(binary: Path, entry: str, model: str) -> str:
    report = run(binary, entry, model)
    print(report.stderr, end="", flush=True)
    report.check_returncode()
    answers = json.loads(report.stdout)
    if not isinstance(answers, list) or not answers or not all(isinstance(b, bool) for b in answers):
        raise SystemExit(f"{entry} {model}: expected a nonempty list of engine answers")
    return " ".join("true" if b else "false" for b in answers)


def controls(binary: Path) -> None:
    # A failure at the first position in a large batch must leave the other
    # four answers observable. A step error or a mixed batch gives no vector.
    if observations(binary, local("choices"), "missing") != "false true false false true":
        raise SystemExit("unexpected order or result after a failed property")
    for stem, model, reason in (
        ("selection", "mixed", "expected a nonempty batch of branching properties"),
        ("orders", "sideways", "unchecked properties"),
        ("orders", "outside", "unchecked properties"),
    ):
        report = run(binary, local(stem), model)
        if report.returncode == 0 or report.stdout or reason not in report.stderr:
            raise SystemExit(f"{stem} {model}: expected refusal, got {report}")
        print(f"{stem} {model}: refused ({reason})", flush=True)


if __name__ == "__main__":
    binary = Path(sys.argv[5]).resolve()
    controls(binary)
    runner = lane(MODULES)
    cases = (*COHORT, (local("choices"), "exits", "true true true true true"))
    for index, (entry, model, expected) in enumerate(cases):
        proved = decide(runner, runner.out / str(index), entry, model)
        observed = observations(binary, entry, model)
        if proved != observed or proved != expected:
            raise SystemExit(f"{entry} {model}: Lean {proved}, Spock {observed}, expected {expected}")
        print(f"{entry} {model}: agree on {proved}", flush=True)
