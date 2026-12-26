"""Check the experimental certificate against Spock and test rejection in the kernel."""
import json
from pathlib import Path
import subprocess
import sys

from ranked import HERE, ROOT, check, propose, prove


def controls(build: Path, out: Path, spock: Path, dump: Path) -> None:
    entry = str((HERE / "controls/cases.spock").relative_to(ROOT))
    failures = {"stuck": "refines marked via State::forget: fairness",
                "starvation": "refines required via State::same: fairness"}
    for model, expected in {"both": "ok", "returns": "ok", "blocked": "error",
                            "stuck": "property", "starvation": "property"}.items():
        result = subprocess.run([spock, "check", entry, "--model", model, "--no-cache", "--json"],
                                cwd=ROOT, capture_output=True, text=True, timeout=60)
        outcome = json.loads(result.stdout)["outcome"]
        if outcome["kind"] != expected or (result.returncode == 0) != (expected == "ok"):
            sys.exit(f"{model}: expected {expected}, got {outcome}")
        if model in failures and outcome["name"] != failures[model]:
            sys.exit(f"expected {failures[model]}, got {outcome}")
        if model == "blocked" and "not machine closed" not in outcome["message"]:
            sys.exit(f"expected a failure of machine closure, got {outcome}")
        print(f"Spock {model}: {expected}")

    job = out / "both"
    prove(build, job, dump, entry, "both")
    (job / "Controls.lean").write_bytes((HERE / "Controls.lean").read_bytes())
    check.compile_module(check.compiler(), build / "lib", job, "Controls")
    prove(build, out / "returns", dump, entry, "returns")
    expected_open = {"stuck": "weak fairness does not follow",
                     "starvation": "weak fairness does not follow",
                     "blocked": "may stop a step of the helper"}
    for model, expected in expected_open.items():
        try:
            propose(build, out / model, entry, model, dump)
        except check.Refusal as error:
            if expected not in str(error):
                raise
            print(f"Rejected {model} at {expected}")
        else:
            sys.exit(f"{model}: unexpected certificate")


if __name__ == "__main__":
    controls(*(Path(arg).resolve() for arg in sys.argv[1:]))
