"""Compare both routes with stock Spock, then exercise the emitted check."""
from dataclasses import replace
import json
import subprocess
import sys

from run_staged import HERE, STAGED, run
from controls import compare
import check_direct
import check_stability


def controls(build: str, lean: str, dump: str, spock: str) -> None:
    for suite in (check_direct, check_stability):
        compare(build, lean, dump, spock, str(suite.HERE / "controls.spock"), suite.CASES, experiment=STAGED)

    cases = {
        "pair_filter": ("ok", "checked"),
        "sliced": ("ok", "checked"),
        "unfair_end": ("fairness", "open: continuation"),
        "bad_boundary": ("invariant", "open: closure"),
        "undefined_before_stability": ("undefined", "open: local condition"),
    }
    entry = str(HERE / "controls.spock")
    for model, (expected, _) in cases.items():
        proc = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                              capture_output=True, timeout=60)
        report = json.loads(proc.stdout)
        outcome = report["outcome"]
        kind = outcome.get("cause", outcome["kind"])
        if kind != expected or (proc.returncode == 0) != (expected == "ok") or (kind == "ok" and report["unchecked"]):
            raise AssertionError((model, expected, report))
        print(f"Spock {model} {kind}", flush=True)
    actual = run.replay(build, lean, dump, entry, tuple(cases), controls=True,
                        experiment=replace(STAGED, controls=HERE / "V11ReplayControls.lean"))
    expected_results = {model: result for model, (_, result) in cases.items()}
    if actual != expected_results:
        raise AssertionError((actual, expected_results))


if __name__ == "__main__":
    controls(*sys.argv[1:])
