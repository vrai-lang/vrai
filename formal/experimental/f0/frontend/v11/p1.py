"""The files that give a v1.1 claim its meaning, with their digests (interface I3).

    python3 -B p1.py BUILD            the checked-in list is that of the sources and of this build
    python3 -B p1.py BUILD --write    write the list

P1 is the whole import closure of SourceStatementV11, in p1.json. StepStatementV11 adds step properties to
it and has a list of its own, p1_step.json, so that p1.json does not change with it. RefineStatementV11 adds
refinement maps to that, with p1_refine.json. AssumeStatementV11 is about models without states, with
p1_assume.json, and LanguageStatementV11 adds local handlers and generic functions, with p1_language.json.
TemporalStatementV11 adds temporal properties and fairness to the refinements, with p1_temporal.json.
ComposeStatementV11 has handlers, generic functions and refinements in one claim, with p1_compose.json, and
FairRefineStatementV11 adds fair refinements to the temporal one, with p1_fair_refine.json. BehaviorStatementV11 has
one fairness for properties and requests, with p1_behavior.json, and PlacedBehaviorStatementV11 the same for a source
that the passes of ComposeStatementV11 change, with p1_placed_behavior.json. OrbitStatementV11 covers a symmetry, with
p1_orbit.json, and RankingStatementV11 one entry of `rankings`, with p1_ranking.json. PastStatementV11 adds properties of the
past and deadlines to the temporal ones, with p1_past.json, BranchStatementV11 those of branching time to these, with
p1_branch.json, ProbStatementV11 those about chances to these, with p1_prob.json, and ConfinedStatementV11 those of a
model with constraints, with p1_confined.json. ProgressStatementV11 pins ordinary fair progress. OmissionStatementV11 names each test expectation
dropped unjudged, with p1_omission.json. A file is
`reused-P0` if v1.0.1 pins it and `new` if not. The v1.0.1 inputs outside the closure are listed as `P0`. A packet pins all of them.
"""
import hashlib
import json
import sys
from pathlib import Path

from build import DUE_GOALS, closure, locate
from pins import PINS, ROOT

LISTS = {"SourceStatementV11": "p1.json", "StepStatementV11": "p1_step.json",
         "RefineStatementV11": "p1_refine.json", "AssumeStatementV11": "p1_assume.json",
         "LanguageStatementV11": "p1_language.json", "TemporalStatementV11": "p1_temporal.json",
         "ComposeStatementV11": "p1_compose.json", "FairRefineStatementV11": "p1_fair_refine.json",
         "BehaviorStatementV11": "p1_behavior.json", "PlacedBehaviorStatementV11": "p1_placed_behavior.json",
         "OrbitStatementV11": "p1_orbit.json", "RankingStatementV11": "p1_ranking.json",
         "FairDeadlineOrigin": "p1_fair_deadline.json",
         "FairPastStatementV11": "p1_fair_past.json",
         "PastStatementV11": "p1_past.json", "BranchStatementV11": "p1_branch.json",
         "ProbStatementV11": "p1_prob.json",
         "SpecRankStatementV11": "p1_spec_rank.json",
         "FairReachStatementV11": "p1_fair_reach.json",
         "ExcludedStatementV11": "p1_excluded_successor.json",
         "RecurrenceStatementV11": "p1_recurrence.json",
         "ProgressStatementV11": "p1_progress.json",
         "ConfinedStatementV11": "p1_confined.json", "OmissionStatementV11": "p1_omission.json",
         "InductiveStatementV11": "p1_inductive.json",
         "HiddenStatementV11": "p1_hidden.json",
         "ContinuationStatementV11": "p1_continuation.json",
         "GradeStatementV11": "p1_grade.json"}
STATEMENTS = Path(__file__).resolve().parent.parent / "statement_v11"


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def found(build: Path, goal: str) -> dict[str, object]:
    old = json.loads((ROOT / PINS).read_text())["inputs"]
    modules, inputs = {}, {}
    for module in sorted(closure([goal])):
        path, name = locate(module, deadline=goal in DUE_GOALS), module.replace(".", "/")
        if not (build / f"lib/{name}.olean").is_file() or digest(build / f"src/{name}.lean") != digest(path):
            raise SystemExit(f"{build} was not built from the present {module}")
        key = str(path.relative_to(ROOT))
        modules[module] = "reused-P0" if key in old else "new"
        inputs[key] = {"group": modules[module], "sha256": digest(path)}
    inputs |= {key: {"group": "P0", "sha256": digest(ROOT / key)} for key in old.keys() - inputs.keys()}
    if drift := sorted(key for key, want in old.items() if inputs[key]["sha256"] != want):
        raise SystemExit(f"v1.0.1 inputs changed: {drift}")
    result = {"statement": goal, "status": "unsigned, inactive", "modules": modules, "inputs": dict(sorted(inputs.items()))}
    if goal == "FairDeadlineOrigin":
        result["seal"] = found(build, "FairDueSeal")
    return result


def check(path: Path, now: dict[str, object], write: bool) -> None:
    if write:
        path.write_text(json.dumps(now, indent=1) + "\n")
    def unique(pairs: list) -> dict:
        if len(dict(pairs)) != len(pairs):
            raise SystemExit(f"duplicate pin in {path.name}")
        return dict(pairs)

    listed = json.loads(path.read_text(), object_pairs_hook=unique)
    if listed != now:
        differ = sorted(k for k in listed["inputs"].keys() | now["inputs"].keys()
                        if listed["inputs"].get(k) != now["inputs"].get(k))
        raise SystemExit(f"{path.name} is not the list of this tree: {differ or 'header or module groups'}")
    groups = list(now["modules"].values())
    print(f"P1: {len(groups)} modules, {groups.count('reused-P0')} reused-P0 and {groups.count('new')} new; "
          f"{len(now['inputs'])} pinned files with P0\n{digest(path)}  {path.name}")


def main() -> None:
    build, flags = Path(sys.argv[1]).resolve(), sys.argv[2:]
    if flags not in ([], ["--write"]):
        raise SystemExit(__doc__)
    for goal, name in LISTS.items():
        check(STATEMENTS / name, found(build, goal), bool(flags))


if __name__ == "__main__":
    main()
