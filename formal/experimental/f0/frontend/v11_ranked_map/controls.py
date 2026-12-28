"""Check the experimental certificate against Spock and test rejection in the kernel."""
import json
from pathlib import Path
import subprocess
import sys

from ranked import HERE, ROOT, certify, check, declarations, export, propose, prove, replay


def intervals(build: Path, out: Path, spock: Path, dump: Path) -> None:
    """Exercise the declared invariant directly, even when discovery could find another one."""
    entry = str((HERE / "controls/balance.spock").relative_to(ROOT))
    for model, expected in (("complete", "ok"), ("lost", "invariant")):
        result = subprocess.run([spock, "check", entry, "--model", model, "--no-cache", "--json"],
                                cwd=ROOT, capture_output=True, text=True, timeout=60)
        outcome = json.loads(result.stdout)["outcome"]
        if outcome["kind"] != expected or (result.returncode == 0) != (expected == "ok"):
            sys.exit(f"{model}: expected {expected}, got {outcome}")
        job = out / model
        graph = export(job, entry, model, dump)
        try:
            cpu, budget = certify(build, job, graph, model, declarations(graph, model))
        except check.Refusal as error:
            if outcome.get("name") != "Account::balanced" or "is lost" not in str(error):
                raise
            print(f"{model}: Spock and writer rejected loss of balance")
            continue
        if expected != "ok":
            sys.exit(f"{model}: unexpected certificate")
        replay(build / "lib", job, cpu, budget)
        (job / "IntervalControls.lean").write_bytes((HERE / "IntervalControls.lean").read_bytes())
        check.compile_module(check.compiler(), build / "lib", job, "IntervalControls")


def faulty_start(build: Path, job: Path, dump: Path) -> None:
    """Read the two maps, then fail in the initializer instead of blaming the maps."""
    entry = str((HERE / "controls/cases.spock").relative_to(ROOT))
    graph = export(job, entry, "bad_start", dump)
    try:
        certify(build, job, graph, "bad_start", declarations(graph, "bad_start"))
    except check.Refusal as error:
        if "result faults" not in str(error):
            raise
        print("Rejected the faulty second start during symbolic initialization")
    else:
        sys.exit("bad_start: unexpected certificate")


def controls(build: Path, out: Path, spock: Path, dump: Path) -> None:
    faulty_start(build, out / "bad_start", dump)
    intervals(build, out, spock, dump)
    entry = str((HERE / "controls/cases.spock").relative_to(ROOT))
    failures = {"extra_start": "refines rises via State::same: initial states",
                "stuck": "refines marked via State::forget: fairness",
                "starvation": "refines required via State::same: fairness"}
    for model, expected in {"both": "ok", "returns": "ok", "blocked": "error",
                            "stuck": "property", "starvation": "property", "extra_start": "property"}.items():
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
    expected_open = {"extra_start": "a start that is none of the spec",
                     "stuck": "weak fairness does not follow",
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
