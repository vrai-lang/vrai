"""Diagnostic scope breakdown for one complete hosted language measurement."""
import argparse
from collections import Counter, defaultdict
from hashlib import sha256
import json
from pathlib import Path
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
import history
import hosted
from inventory import inventory, require
from validate import ALL, REVISION, evaluate, same_json, unique


GROUPS = {"Interactions": "Combinations", "Flagged": "Extensions"}
STATUSES = ("checked", "partial", "unsupported", "resource", "unknown", "untested")
DECLARATIONS = {"setting.hidden", "setting.inputs", "setting.environment", "setting.log"}


def duty(key: str) -> str:
    if key in DECLARATIONS:
        return "declaration"
    if key == "setting.rankings":
        return "projected_ranking"
    if key.startswith("expect."):
        return "grade"
    return "semantic"


def witness(case: dict) -> dict:
    _, _, entry, _, model = case["command"]
    result = case["answer"][1]["result"]
    engine = result.get("engine", "stateless" if "assumptions" in result else "no certificate")
    return dict(entry=entry, model=model, engine=engine, verdict=result["status"],
                request=result.get("receipt", {}).get("request"), scope=result.get("scope"))


def subtotal(rows: list[dict]) -> dict:
    counts = Counter(row["raw"] for row in rows)
    # One bucket per ID, ordered positive / negative. Engines can differ.
    engines = Counter(" / ".join(side["engine"] for side in row["pair"])
                      for row in rows if row["semantic_checked"])
    return dict(catalogued=len(rows), raw={s: counts[s] for s in STATUSES},
                semantic_checked=engines.total(), semantic_by_engine=engines)


def breakdown(catalog: dict, cases: dict, outcomes: dict, prior: dict) -> dict:
    statuses = history.catalog_statuses(catalog, outcomes)
    require(outcomes.keys() <= statuses.keys(), "missing or excluded exercise")
    changes = history.comparison(prior["statuses"], statuses)
    rows = {}
    groups = defaultdict(list)
    areas = defaultdict(list)
    auxiliary = {name: dict(evidence="unavailable", ids=[])
                 for name in ("declaration", "projected_ranking", "grade")}
    for key, status in statuses.items():
        area, _, _ = catalog[key]
        group = GROUPS.get(area, "Core")
        kind = duty(key)
        if kind in auxiliary:
            auxiliary[kind]["ids"].append(key)
        row = dict(group=group, area=area, raw=status, reason=outcomes[key][1] if key in outcomes else None,
                   duty=kind, semantic_checked=kind == "semantic" and status == "checked",
                   pair=[witness(case) for case in cases.get(key, [])])
        rows[key] = row
        groups[group].append(row)
        areas[area].append(row)
    return dict(raw_comparison=changes, reference={k: prior[k] for k in ("revision", "date", "review")},
                groups={k: subtotal(v) for k, v in groups.items()},
                areas={k: subtotal(v) for k, v in areas.items()}, auxiliary=auxiliary,
                outside_catalog={"expect.assumption": "unavailable"}, rows=rows)


def check_requests(cases: dict) -> None:
    """Each receipt digest names one validated command within this measurement."""
    commands = {}
    for key, pair in cases.items():
        for case in pair:
            result = case["answer"][1]["result"]
            if result["status"] == "unverified":
                continue
            request = result["receipt"]["request"]
            require(request != "0" * 64, f"{key}: empty request")
            command = case["command"]
            previous = commands.setdefault(request, command)
            require(previous == command, f"{key}: reused request for {previous} and {command}")


def compare(artifact: Path, revision: str, runner: str) -> dict:
    """Bind both files to external pins. Never use summary counts as evidence."""
    raw = (artifact / "raw.json").read_bytes()
    data = json.loads(raw, object_pairs_hook=unique)
    summary = json.loads((artifact / "summary.json").read_bytes(), object_pairs_hook=unique)
    require(revision != REVISION and summary["revision"] == data["revision"] == revision,
            "stale revision")
    require(summary["run"] == data["run"], "mismatched run")
    require(re.fullmatch("[1-9][0-9]*", runner) and
            summary["cost"]["runner"] == data["measurement"]["runner"] == runner, "wrong runner")
    require(summary["sha256"] == sha256(raw).hexdigest(), "wrong raw digest")
    require(same_json({k: summary["cost"][k] for k in data["measurement"]}, data["measurement"]),
            "inconsistent measurement")
    selected = list(ALL)
    require(summary["diagnostic"] is True and summary["full"] is True and
            summary["selected"] == selected and data["cases"].keys() == ALL.keys(),
            "expected full diagnostic selection")
    outcomes = evaluate(data, revision, selected)
    check_requests(data["cases"])
    hosted.check_selected_candidates(selected, data["cases"])
    report = breakdown(inventory(), data["cases"], outcomes, history.previous())
    require(same_json(summary["results"], outcomes), "inconsistent results")
    require(same_json(summary["comparison"], report["raw_comparison"]) and
            summary["reviewed_reference"] == report["reference"]["review"], "inconsistent history")
    return dict(diagnostic=True, revision=revision, runner=runner, run=data["run"],
                sha256=summary["sha256"], **report)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("artifact", type=Path, help="directory containing raw.json and summary.json")
    parser.add_argument("revision", help="expected measurement checkout SHA")
    parser.add_argument("runner", help="expected GitHub Actions run ID")
    args = parser.parse_args()
    print(json.dumps(compare(args.artifact, args.revision, args.runner), indent=2, ensure_ascii=False))
