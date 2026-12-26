"""Check the experimental certificate against Spock and test rejection in the kernel."""
import json
from pathlib import Path
import subprocess
import sys

import fair
from ranked import HERE, ROOT, certify, check, declarations, export, propose, replay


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


def controls(build: Path, out: Path, spock: Path, dump: Path) -> None:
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

    # One source, two models with different effective constraints.
    small = str((HERE.parent / "v11/controls/fair_refine/cases.spock").relative_to(ROOT))
    for name, route in (("arrives", fair.Route.FINITE), ("constrained", fair.Route.WITHIN)):
        selected = fair.prove(build, out / name, spock, dump, small, name)
        if selected is not route:
            sys.exit(f"{name}: expected {route}, got {selected}")

    job = out / "both"
    if fair.prove(build, job, spock, dump, entry, "both") is not fair.Route.RANKED:
        sys.exit("missed the declared ranking")
    (job / "Controls.lean").write_bytes((HERE / "Controls.lean").read_bytes())
    check.compile_module(check.compiler(), build / "lib", job, "Controls")
    if fair.prove(build, out / "returns", spock, dump, entry, "returns") is not fair.Route.RANKED:
        sys.exit("missed the inherited ranking")
    if fair.select(build / "lib", dump, entry, "starvation") is not fair.Route.WITHIN:
        sys.exit("strong fairness passed to a weak-only proof")
    expected_open = {"extra_start": "a start that is none of the spec",
                     "stuck": "weak fairness does not follow",
                     "starvation": "weak fairness does not follow",
                     "blocked": "may stop a step of the helper"}
    for model, expected in expected_open.items():
        try:
            if model == "starvation":
                # Even an explicit choice of the symbolic route must refuse a strong goal.
                propose(build, out / model, entry, model, dump)
            else:
                fair.prove(build, out / model, spock, dump, entry, model)
        except check.Refusal as error:
            if expected not in str(error):
                raise
            print(f"Rejected {model} at {expected}")
        else:
            sys.exit(f"{model}: unexpected certificate")


if __name__ == "__main__":
    controls(*(Path(arg).resolve() for arg in sys.argv[1:]))
