"""Reconstruct only the 16 #586 current identities from the pinned scored facts."""
from pathlib import Path
import json
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3] / "spock"
PIN = "9cd3e578fd5f26a74d8b661d2c88723c0f231c00"
OTHER = ("assumptions_only assumptions constraints step_constraints inductive step_properties "
         "fairness refinements rankings closure covers symmetry view terminal properties").split()


def historical(name: str) -> bytes:
    return subprocess.check_output(["git", "show", f"{PIN}:ci/baseline/results/{name}"], cwd=ROOT)


def inventory(install: Path, out: Path) -> None:
    facts = json.loads(historical("slice/current/facts.json"))
    exits = {x["identity"]: x["exit"] for x in
             map(json.loads, historical("current/attempts.jsonl").splitlines()) if x["path"] == "rust"}
    selected = [f for f in facts["identities"] if f["loaded"] and f["deadlock"] and f["invariants"]
                and f["expect"] is None and not any(f[k] for k in OTHER)]
    if len({f["identity"] for f in selected}) != 16 or len(selected) != 16:
        raise ValueError("wrong #586 cohort")
    out.mkdir()
    rows = []
    for i, f in enumerate(selected):
        spec, model = f["entry"], f["model"]
        graph = json.loads(subprocess.check_output(
            [install / "surface_ast_dump", "--inventory", spec], cwd=ROOT))
        for unit in graph["files"]:
            name = unit["path"]
            if (ROOT / name).read_bytes() != subprocess.check_output(
                    ["git", "show", f"{facts['revision']}:spock/{name}"], cwd=ROOT):
                raise ValueError(f"changed input {name}")
        path = out / f"{i}.json"
        subprocess.run([install / "spock", "check", spec, "--model", model, "--ir-json", path],
                       cwd=ROOT, check=True, timeout=90)
        program = json.loads(path.read_bytes())
        if not program["model"]["deadlock"] or program["model"]["name"] != model:
            raise ValueError(f"wrong IR selection {model}")
        rows.append(dict(entry=spec, model=model, graph=graph, program=program,
                         historicalExit=exits[f["identity"]]))
    (out / "inventory.json").write_text(json.dumps(rows))


if __name__ == "__main__":
    inventory(*(Path(p).resolve() for p in sys.argv[1:]))
