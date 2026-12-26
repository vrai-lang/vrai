"""The one review index for #577: every statement that a v1.1 result can make, with what a reviewer needs for it.

    python3 -B index.py                    index.json is that of this tree, as far as the sources say
    python3 -B index.py BUILD              the same, and the gate in BUILD asks for what the index lists
    python3 -B index.py BUILD --write      write index.json

BUILD is a library with the CLI in it, made by `cache_build.py build --layer cli`. Unsigned and inactive: the index gives
no statement any standing, and no script here can sign. `cli/check.py` reads the digests, and gives no result by a
statement whose sources are others than the ones listed here.
"""
import hashlib
import json
import os
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
STATEMENTS = FRONTEND / "statement_v11"
ROOT = HERE.parents[4]
INDEX = HERE / "index.json"
PINS = "formal/experimental/f0/frontend/review/pins.json"
CLOSED = ["whole", "slots", "slotsC"]
TRACES = ["whole", "spans", "spansC"]
# By statement: its name in `Report.Statement`, its manifest, how its evidence is replayed, the controls that attack it,
# and what no claim of it says beyond its own scope.
ROWS = {
    "AssumeStatementV11.Claim": ("assumptions", "p1_assume.json", ["assumptions"], ["v11/controls/assume"],
                                 "It is about no state, so it is never full."),
    "SourceStatementV11.Claim": ("source", "p1.json", [*CLOSED, "spans", "spansC", "symbolic"], ["v11/controls.py"],
                                 "Steps, requests and fairness are omitted if the source sets them."),
    "StepStatementV11.Claim": ("step", "p1_step.json", [*CLOSED, "spansC", "edge", "symbolic"], ["v11/controls.py"],
                               "Requests stay pending."),
    "RefineStatementV11.Claim": ("refine", "p1_refine.json", [*CLOSED, "spansC", "edge", "map", "symbolic"],
                                 ["v11/controls/refine"], "A request whose spec states a fairness stays pending."),
    "TemporalStatementV11.Claim": ("temporal", "p1_temporal.json", ["whole", "lasso"], ["v11/controls/temporal"],
                                   "A property without a proof stays open, and so does the fairness."),
    "PastStatementV11.Claim": ("past", "p1_past.json", ["whole", "slots", "miss"], ["v11_past/controls.py"],
                               "Every result is finite: a proof lists the states of the model. Only without a fairness, a constraint "
                               "and a symmetry."),
    "BranchStatementV11.Claim": ("branch", "p1_branch.json", ["whole", "slots"], ["v11_branch/controls.py"],
                                 "Every result is finite, and so is one that a property fails: it lists the states of the "
                                 "model. Only without a fairness, a constraint and a symmetry. No "
                                 "`possibly_fair` and no probability."),
    "ProbStatementV11.Claim": ("prob", "p1_prob.json", ["whole", "slots"], ["v11_prob/controls.py"],
                               "Every result is finite: it lists the states of the model. It is about all positive weights, since "
                               "the source gives none. The chance of a goal is a limit over finite runs, and that it is the measure "
                               "of the infinite ones is not proved. Only if every property of the model is a question about chances "
                               "of `eventually` one state, and without a fairness, a constraint and a symmetry."),
    "ConfinedStatementV11.Claim": ("confined", "p1_confined.json", ["whole", "slotsC", "exit", "round"],
                                   ["v11_confined/controls.py"],
                                   "Only a model with constraints and without a symmetry. Every result is finite, and full only within "
                                   "the constraints."),
    "FairRefineStatementV11.Claim": ("fairRefine", "p1_fair_refine.json", ["whole", "map", "clause"],
                                     ["v11/controls/fair_refine"], "Binders and views in the fairness of properties are not read."),
    "BehaviorStatementV11.Claim": ("behavior", "p1_behavior.json", ["whole", "map", "lasso", "clause"],
                                   ["v11/controls/behavior"], "The CLI attempts no failing behavior in a model whose fairness watches a view."),
    "ComposeStatementV11.Claim": ("compose", "p1_compose.json", [*CLOSED, "spansC", "edge", "map"],
                                  ["v11/controls/compose", "v11/controls/handle", "v11/controls/generic"],
                                  "Fairness is omitted."),
    "ComposeStatementV11.ImportClaim": ("imports", "p1_compose.json", [*CLOSED, "spansC", "edge", "map"],
                                        ["v11/controls/imports"], "Every place is one of the flat file, and `origins` has its source."),
    "PlacedBehaviorStatementV11.Claim": ("placedBehavior", "p1_placed_behavior.json", ["whole", "map", "lasso", "clause"],
                                         ["v11/controls/behavior", "v11/controls/imports"],
                                         "Every place is one of the flat file, and `origins` has its source."),
    "OrbitStatementV11.Claim": ("orbit", "p1_orbit.json", ["orbit"], ["v11/controls/orbit"],
                                "Only a model without constraints, step properties and requests has one here."),
    "RankingStatementV11.Claim": ("ranking", "p1_ranking.json", ["symbolic"], ["v11_rank/controls.py"],
                                  "Always projected. `cli/check.py` and the binary refuse a full one."),
}
# The files that decide which statement a job proves, and that check it.
DISPATCH = ["cli/Report.lean", "cli/SymReport.lean", "cli/Select.lean", "cli/Release.lean", "cli/check.py"]
GATE = "`cli/exercise.py` attacks the dispatch, the receipts and the gate for every statement."


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def facts(build: Path) -> dict[str, dict[str, object]]:
    """What the gate in this build asks for, printed by the gate's own definitions."""
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=ROOT / "formal/Surface", text=True).strip()
    for name in ("Report", "Release"):
        if digest(build / f"src/{name}.lean") != digest(FRONTEND / f"cli/{name}.lean"):
            raise SystemExit(f"{build} was not built from the present {name}")
    with tempfile.TemporaryDirectory() as tmp:
        (Path(tmp) / "Index.lean").write_bytes((HERE / "Index.lean").read_bytes())
        subprocess.run([lean, "-j1", "-DwarningAsError=true", "Index.lean"], cwd=tmp, check=True,
                       env=dict(os.environ, LEAN_PATH=str(build / "lib")))
        return json.loads((Path(tmp) / "index.facts.json").read_text())


def row(name: str, obligations: object, parts: object) -> dict[str, object]:
    dispatched, manifest, routes, controls, limits = ROWS[name]
    module = name.rpartition(".")[0]
    listed = json.loads((STATEMENTS / manifest).read_text())
    if listed["statement"] != module or listed["status"] != "unsigned, inactive":
        raise SystemExit(f"{manifest} is not the list of {module}")
    files = {path: entry["sha256"] for path, entry in listed["inputs"].items()}
    if drift := sorted(path for path, want in files.items() if digest(ROOT / path) != want):
        raise SystemExit(f"{manifest} is stale: {drift}")
    for path in controls:
        if not (FRONTEND / path).exists():
            raise SystemExit(f"no controls at {path}")
    # The module of each file, as the library names it.
    named = {Path(path).stem if "/Surface/Surface/" not in path else f"Surface/{Path(path).stem}": sha
             for path, sha in files.items() if listed["inputs"][path]["group"] != "P0"}
    if set(named) != {m.replace(".", "/") for m in listed["modules"]}:
        raise SystemExit(f"{manifest}: files and modules differ")
    groups = list(listed["modules"].values())
    return {"dispatch": f"Report.Statement.{dispatched}", "file": f"statement_v11/{module}.lean",
            "manifest": {"file": f"statement_v11/{manifest}", "sha256": digest(STATEMENTS / manifest)},
            "closure": {"modules": len(groups), "reused-P0": groups.count("reused-P0"), "new": groups.count("new")},
            "sources": dict(sorted(named.items())), "evidence": routes, "obligations": obligations,
            # What a result by it has: at least one of each list in `needs`, any in `may`, and nothing else.
            "parts": parts,
            "controls": controls, "limits": limits}


def wrapper(module: str, file: str, controls: str, limits: str) -> dict[str, object]:
    """A claim around a dispatched statement. Its sources have their own unsigned inventory."""
    manifest = STATEMENTS / file
    listed = json.loads(manifest.read_text())
    if listed["statement"] != module or listed["status"] != "unsigned, inactive":
        raise SystemExit(f"{file} is not the list of {module}")
    files = {path: entry["sha256"] for path, entry in listed["inputs"].items()}
    if drift := sorted(path for path, want in files.items() if digest(ROOT / path) != want):
        raise SystemExit(f"{file} is stale: {drift}")
    named = {Path(path).stem if "/Surface/Surface/" not in path else f"Surface/{Path(path).stem}": sha
             for path, sha in files.items() if listed["inputs"][path]["group"] != "P0"}
    return {"claim": f"{module}.Claim", "file": f"statement_v11/{module}.lean",
            "manifest": {"file": f"statement_v11/{file}", "sha256": digest(manifest)},
            "sources": dict(sorted(named.items())),
            "controls": [controls], "limits": limits}


def index(found: dict[str, dict[str, object]]) -> dict[str, object]:
    if set(found["statements"]) != set(ROWS):
        raise SystemExit(f"the dispatch has other statements: {sorted(set(found['statements']) ^ set(ROWS))}")
    return {
        "status": "unsigned, inactive", "issue": 577,
        "rule": "Only a human signs. No statement here is reviewed, and none has the standing of the v1.0.1 profile.",
        "compiler": (ROOT / "formal/Surface/lean-toolchain").read_text().strip(),
        "pins": {"file": PINS, "sha256": digest(ROOT / PINS)},
        "dispatch": {path: digest(FRONTEND / path) for path in DISPATCH}, "gate": GATE,
        "statements": {name: row(name, found["statements"][name], found["parts"][name]) for name in sorted(ROWS)},
        "omission": wrapper("OmissionStatementV11", "p1_omission.json", "cli/exercise.py",
                            "Only `expect = ok`, `deadlock` and `empty_init`. It says nothing of what a test run finds."),
        "inductive": wrapper("InductiveStatementV11", "p1_inductive.json", "cli/exercises/inductive.py",
                             "Checks state predicates. It does not say that the supplied list alone is inductive."),
        "hidden": wrapper("HiddenStatementV11", "p1_hidden.json", "cli/exercises/hidden.py",
                          "An ordinary check includes all hidden actions. No log is checked."),
        "routes": found["routes"], "outcomes": found["outcomes"], "excluded": found["excluded"],
    }


def main() -> None:
    args = sys.argv[1:]
    if len(args) > 2 or args[1:] not in ([], ["--write"]) or args[:1] == ["--write"]:
        raise SystemExit(__doc__)
    if args:
        found = facts(Path(args[0]).resolve())
    else:
        # What only the gate can say is taken as it is listed.
        old = json.loads(INDEX.read_text())
        found = {"statements": {name: entry["obligations"] for name, entry in old["statements"].items()},
                 "parts": {name: entry["parts"] for name, entry in old["statements"].items()},
                 **{name: old[name] for name in ("routes", "outcomes", "excluded")}}
    now = json.dumps(index(found), indent=1, sort_keys=True, ensure_ascii=False) + "\n"
    if args[1:]:
        INDEX.write_text(now)
    if INDEX.read_text() != now:
        old = json.loads(INDEX.read_text())
        new = json.loads(now)
        differ = sorted(k for k in old.keys() | new.keys() if old.get(k) != new.get(k))
        raise SystemExit(f"index.json is not the index of this tree: {differ or 'format'}")
    print(f"{len(ROWS)} statements, unsigned and inactive\n{digest(INDEX)}  {INDEX.name}")


if __name__ == "__main__":
    main()
