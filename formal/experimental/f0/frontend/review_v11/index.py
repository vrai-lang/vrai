"""Generate the unsigned, inactive review index from a compiled CLI library.

    python3 -B index.py BUILD

Only a human can sign. The CLI reads committed statement pins directly, never this output.
"""
import hashlib
import json
import os
import runpy
import subprocess
import sys
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
STATEMENTS = FRONTEND / "statement_v11"
ROOT = HERE.parents[4]
INDEX = HERE / "index.json"
CONTRACT = HERE / "contract.json"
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
    "TemporalStatementV11.Claim": ("temporal", "p1_temporal.json", ["whole", "slots", "lasso"],
                                   ["v11/controls/temporal", "cli/exercises/temporal_quotient.py"],
                                   "Replay checks concrete states even when search groups them. "
                                   "A property without a proof stays open, and so does the fairness."),
    "PastStatementV11.Claim": ("past", "p1_past.json", ["whole", "slots", "miss", "symbolic"],
                               ["v11_past/controls.py", "cli/exercises/history_induction.py"],
                               "No fairness, constraint or symmetry. History induction requires a full proof of every "
                               "property, all about the past, with no step obligations or refinement requests. "
                               "Deadlines, mixed claims and refutations require finite replay."),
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
                                   ["v11/controls/behavior", "cli/exercises/bound_properties.py",
                                    "cli/exercises/fair_response_quotient.py"],
                                   "The CLI attempts no failing behavior in a model whose fairness watches a view."),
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
    "SpecRankStatementV11.Claim": ("specRank", "p1_spec_rank.json", ["symbolic"],
                                  ["v11_ranked_map/spec_controls.py"],
                                  "One constrained fair map and weak goal with an optional ranked response."),
    "FairReachStatementV11.Claim": ("fairReach", "p1_fair_reach.json", ["symbolic"],
                                    ["cli/exercises/fair_reach.py"],
                                    "One root fair reachability property. The bound ends at the hit. "
                                    "No global fair continuation or linear-time claim."),
    "ExcludedStatementV11.Claim": ("excluded", "p1_excluded_successor.json", ["excluded_successor"],
                                    ["cli/exercises/excluded_successor.py"],
                                    "An admitted prefix followed by one raw excluded edge. "
                                    "The identified invariant is the first failing state slot."),
    "RecurrenceStatementV11.Claim": ("recurrence", "p1_recurrence.json", ["slotsC"],
                                     ["cli/exercises/conditional_recurrence.py", "v11_recurrence/V11RecurrenceControls.lean"],
                                     "One conditional recurrence on admitted fair runs. Premise evidence is separate."),
    "ProgressStatementV11.Claim": ("progress", "p1_progress.json", ["symbolic"],
                                   ["cli/exercises/fair_progress.py", "v11_progress/auto/fair_controls.py"],
                                   "All properties, steps and fairness together. No constraints or refinements."),
}
# The files that decide which statement a job proves, and that check it.
DISPATCH_MODULES = ("Report", "SymReport", "KeyRequest", "KeyEvidence", "Select", "Release", "GradeRelease", "RecurrenceDriver")
DISPATCH = [f"cli/{name}.lean" for name in DISPATCH_MODULES] + ["cli/FairReachReview.lean", "cli/FairReachConfirm.lean",
    "cli/ExcludedPropose.lean", "cli/ExcludedReview.lean", "cli/ExcludedConfirm.lean", "cli/check.py", "v11_recurrence/run.py",
    "v11_recurrence/V11RecurrenceSearch.lean", "v11_recurrence/RecurrenceEvidence.lean"]
GATE = "`cli/exercise.py` attacks the dispatch, the receipts and the gate for every statement."
PROGRESS = ["cli/progress.py", "v11_progress/ProgressAudit.lean", "v11_progress/check.py",
            "v11_progress/auto/propose.py"]


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def facts(build: Path) -> dict[str, dict[str, object]]:
    """What the gate in this build asks for, printed by the gate's own definitions."""
    lean = subprocess.check_output(["elan", "which", "lean"], cwd=ROOT / "formal/Surface", text=True).strip()
    for name in DISPATCH_MODULES:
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


def auxiliary(module: str, filename: str, controls: str, limits: str,
              claims: list[str] | None = None) -> dict[str, object]:
    """An additional claim cannot be a standalone model verdict."""
    manifest = STATEMENTS / filename
    listed = json.loads(manifest.read_text())
    if listed["statement"] != module or listed["status"] != "unsigned, inactive":
        raise SystemExit(f"{filename} is not the list of {module}")
    files = {path: entry["sha256"] for path, entry in listed["inputs"].items()}
    if drift := sorted(path for path, want in files.items() if digest(ROOT / path) != want):
        raise SystemExit(f"{filename} is stale: {drift}")
    named = {Path(path).stem if "/Surface/Surface/" not in path else f"Surface/{Path(path).stem}": sha
             for path, sha in files.items() if listed["inputs"][path]["group"] != "P0"}
    names = {"claims": claims} if claims else {"claim": f"{module}.Claim"}
    return {**names, "file": f"statement_v11/{module}.lean",
            "manifest": {"file": f"statement_v11/{filename}", "sha256": digest(manifest)},
            "sources": dict(sorted(named.items())), "controls": [controls], "limits": limits}


def index(found: dict[str, dict[str, object]]) -> dict[str, object]:
    if set(found["statements"]) != set(ROWS):
        raise SystemExit(f"the dispatch has other statements: {sorted(set(found['statements']) ^ set(ROWS))}")
    return {
        "projected_rank": auxiliary("RankingStatementV11", "p1_ranking.json", "cli/exercises/projected_rank.py",
                                    "Finite projected state safety only. Failed refutes strict decrease, never the property.",
                                    ["RankingStatementV11.Eventually.Certified", "RankingStatementV11.Eventually.Failed"]),
        "status": "unsigned, inactive", "issue": 577,
        "rule": "Only a human signs. No statement here is reviewed, and none has the standing of the v1.0.1 profile.",
        "compiler": (ROOT / "formal/Surface/lean-toolchain").read_text().strip(),
        "pins": {"file": PINS, "sha256": digest(ROOT / PINS)},
        "dispatch": {path: digest(FRONTEND / path) for path in DISPATCH + PROGRESS + ["v11_ranked_map/spec_run.py", "v11_ranked_map/ranked.py", "v11_ranked_map/SpecRankAudit.lean"]}, "gate": GATE,
        "statements": {name: row(name, found["statements"][name], found["parts"][name]) for name in sorted(ROWS)},
        "omission": auxiliary("OmissionStatementV11", "p1_omission.json", "cli/exercise.py",
                              "Only `expect = ok`, `deadlock` and `empty_init`. It says nothing of what a test run finds."),
        "test_grade": auxiliary("GradeStatementV11", "p1_grade.json", "cli/justfile grades",
                                "Occurrence only. First-outcome agreement is checked by Rust."),
        "routes": found["routes"], "outcomes": found["outcomes"], "excluded": found["excluded"],
    }


def check_contract(found: dict[str, dict[str, object]]) -> None:
    names = found["statements"].keys()
    if names != found["parts"].keys():
        raise SystemExit("gate statements and result shapes differ")
    expected = {"statements": {name: {"parts": found["parts"][name], "obligations": found["statements"][name]}
                               for name in names}}
    if json.loads(CONTRACT.read_text()) != expected:
        raise SystemExit("contract.json differs from the compiled shapes or obligations")
    checker = runpy.run_path(str(FRONTEND / "cli/check.py"))
    if (checker["MANIFESTS"] != {name: row[1] for name, row in ROWS.items()}
            or checker["GRADE"] != ("GradeStatementV11", "p1_grade.json")
            or checker["OMISSION"] != ("OmissionStatementV11", "p1_omission.json")):
        raise SystemExit("CLI statement pins differ from the review rows")


def main() -> None:
    if len(sys.argv) != 2 or sys.argv[1].startswith("-"):
        raise SystemExit(__doc__)
    build = Path(sys.argv[1]).resolve(strict=True)
    # Check every P1 closure against source, build copies, compiled modules and P0, including the omission wrapper.
    subprocess.run([sys.executable, "-B", str(FRONTEND / "v11/p1.py"), str(build)], check=True)
    found = facts(build)
    check_contract(found)
    INDEX.write_text(json.dumps(index(found), indent=1, sort_keys=True, ensure_ascii=False) + "\n")
    print(f"{len(ROWS)} statements, unsigned and inactive\n{digest(INDEX)}  {INDEX.name}")


if __name__ == "__main__":
    main()
