"""Replay both experimental arms and compare complete, session-bound evidence."""

from __future__ import annotations

import json
import os
from pathlib import Path
import sys

from restore import check
from seed import ROOT, sha

sys.path.insert(0, str(ROOT / "ci/baseline"))
import hosted_report as report
from hosted_install import receipt, session
from hosted_plan import cohorts, SNAPSHOTS
from hosted_shard import public
from inventory import canonical
from strict import unique


def decisions(rows: dict) -> dict:
    return {key: {"source": row["source_sha256"], **{
        path: {field: row[path][field] for field in
               ("outcome", "verdict", "failing", "requests", "exit", "timed_out")}
        for path in ("strict", "rust")}} for key, row in rows.items()}


def aggregate(temp: Path, mode: str) -> None:
    out = temp / "results"
    evidence = out / "evidence"
    reports = out / "reports"
    expected = os.environ["RECEIPT"]
    build = receipt(evidence / "receipt.json", expected)
    check(mode in build and ("warm" in build) != ("cold" in build), "wrong arm")
    files = evidence / "objects.json"
    check(sha(files) == os.environ["OBJECTS"], "object inventory digest mismatch")
    files.rename(out / "objects.json")
    incoming = temp / "incoming"
    prefix = f"mq-{mode}-"
    for part in list(incoming.iterdir()):
        check(part.name.startswith(prefix), "cross-arm evidence")
        part.rename(incoming / part.name.removeprefix(prefix))
    if mode == "cold":
        # Stock aggregate, scoring and acceptance are authoritative.
        report.main([str(evidence), str(reports), expected, "hosted"])
    else:
        check(os.environ["SHARD_STATUS"] == "success", "failed experimental shard")
        report.gather(incoming, evidence, build["session"]["attempt"])
        parts = {int(p.stem.removeprefix("shard-")): json.loads(public(p.read_text()), object_pairs_hook=unique)
                 for p in evidence.glob("shard-*.json")}
        rows = report.reconcile(build, expected, cohorts(), parts)
        reports.mkdir()
        for name, data in rows.items():
            report.save(reports / f"{name}.json", {"rows": data, "summary": report.summary(data)})
    report.main(["accept"])
    snapshots = {}
    for name in SNAPSHOTS:
        rows = json.loads((reports / f"{name}.json").read_bytes())["rows"]
        snapshots[name] = decisions(rows)
    result = {"session": build["session"], "arm": mode, "plan": build["plan"],
              "objects": json.loads((out / "objects.json").read_bytes()),
              "pins": build["installation"]["pins"], "snapshots": snapshots}
    path = out / "comparison.json"
    path.write_bytes(canonical(result))
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as stream:
        print("comparison=" + sha(path), file=stream)


def compare(cold: dict, warm: dict, context: dict) -> None:
    check(cold["arm"] == "cold" and warm["arm"] == "warm", "wrong arms")
    check(cold["session"] == warm["session"] == context, "different run, attempt or revision")
    check(cold["plan"] == warm["plan"], "different shard plans")
    check(len(cold["objects"]) == 297 and cold["objects"] == warm["objects"], "object mismatch")
    check(cold["pins"]["checker"] == warm["pins"]["checker"], "checker seal mismatch")
    for name, (_, size) in SNAPSHOTS.items():
        a, b = (arm["snapshots"][name] for arm in (cold, warm))
        check(len(a) == size and a.keys() == b.keys(), f"incomplete {name} comparison")
        different = [key for key in a if a[key] != b[key]]
        check(not different, f"{name} decision differences: {different}")
        print(f"{name}: {size} matching strict and Rust results")
    print("Matched 297 objects and checker seal", cold["pins"]["checker"])


if __name__ == "__main__":
    temp = Path(os.environ["RUNNER_TEMP"])
    if sys.argv[1] == "aggregate":
        aggregate(temp, os.environ["MODE"])
    else:
        arms = {}
        for arm in ("cold", "warm"):
            path = temp / arm / "comparison.json"
            check(sha(path) == os.environ[arm.upper()], "comparison digest mismatch")
            arms[arm] = json.loads(path.read_bytes(), object_pairs_hook=unique)
        compare(arms["cold"], arms["warm"], session())
