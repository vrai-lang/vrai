"""Compare the experimental proof with the ordinary engine on independent controls."""
import json
import subprocess
import sys

from run import Experiment, HERE, RECURRENCE, replay

EXPECTED = {
    "separate": ("ok", "checked"),
    "finished": ("ok", "checked"),
    "stutter": ("property", "open: local condition"),
    "common": ("property", "open: local condition"),
    "malformed_guard": ("property", "open: property"),
    "raw": ("fairness", "open: continuation"),
    "blocked": ("fairness", "open: continuation"),
    "trapped": ("fairness", "open: continuation"),
}


def compare(build: str, lean: str, dump: str, spock: str, entry: str,
            cases: dict[str, tuple[str, str]], experiment: Experiment = RECURRENCE) -> None:
    for model, (expected, _) in cases.items():
        proc = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                              capture_output=True, timeout=60)
        report = json.loads(proc.stdout)
        outcome = report["outcome"]
        kind = outcome.get("cause", outcome["kind"])
        if kind != expected or proc.returncode != {"ok": 0, "property": 1, "invariant": 1, "fairness": 150}[expected]:
            raise AssertionError((model, expected, report))
        if kind == "ok" and report["unchecked"]:
            raise AssertionError(report)
        print(f"Spock {model} {kind}", flush=True)
    actual = replay(build, lean, dump, entry, tuple(cases), controls=True, experiment=experiment)
    for model, (_, result) in cases.items():
        if actual[model] != result:
            raise AssertionError((model, result, actual[model]))


if __name__ == "__main__":
    compare(*sys.argv[1:], str(HERE / "controls.spock"), EXPECTED)
