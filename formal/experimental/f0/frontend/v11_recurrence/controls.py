"""Compare the experimental proof with the ordinary engine on independent controls."""
import json
import subprocess
import sys

from run import HERE, replay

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


def main(build: str, lean: str, dump: str, spock: str) -> None:
    entry = str(HERE / "controls.spock")
    for model, (expected, _) in EXPECTED.items():
        proc = subprocess.run([spock, "check", entry, "--model", model, "--json", "--no-cache"],
                              capture_output=True, timeout=60)
        report = json.loads(proc.stdout)
        outcome = report["outcome"]
        kind = outcome.get("cause", outcome["kind"])
        if kind != expected or proc.returncode != {"ok": 0, "property": 1, "fairness": 150}[expected]:
            raise AssertionError((model, expected, report))
        if kind == "ok" and report["unchecked"]:
            raise AssertionError(report)
        print(f"Spock {model} {kind}", flush=True)
    actual = replay(build, lean, dump, entry, tuple(EXPECTED), controls=True)
    for model, (_, result) in EXPECTED.items():
        if actual[model] != result:
            raise AssertionError((model, result, actual[model]))


if __name__ == "__main__":
    main(*sys.argv[1:])
