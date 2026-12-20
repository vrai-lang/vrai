"""Reconstruct acceptance solely from complete, receipt-bound shard evidence."""

from __future__ import annotations

from collections import Counter
import json
import math
import os
from pathlib import Path
import re
import sys
from typing import Any

from hosted_install import receipt
from hosted_plan import Cohort, cohorts, plan
from hosted_shard import Answer, LIMITS, measured, public, replay
from inventory import canonical, git, require, sha256
from rows import Outcome, Row, Verdict
from strict import unique

CLASSES = ("certified_safety", "certified_violation", "unsupported", "load_failure",
           "inconclusive", "resource_exhaustion", "evidence_failure")


def classification(answer: Row | Answer) -> str:
    if answer.verdict is not None:
        return "certified_safety" if answer.verdict is Verdict.SAFE else "certified_violation"
    return {Outcome.LOAD_FAILURE: "load_failure", Outcome.UNSUPPORTED: "unsupported",
            Outcome.OPEN_OBLIGATION: "inconclusive", Outcome.RESOURCE_EXHAUSTED: "resource_exhaustion",
            Outcome.VERIFIER_FAILURE: "evidence_failure", Outcome.UNAVAILABLE: "evidence_failure"}[answer.outcome]


def compare(old: Row, strict: Answer, rust: Answer) -> dict:
    current = strict.verdict, strict.failing
    previous = old.verdict, old.failing_request
    if old.verdict is None and strict.verdict is not None:
        change = "gain"
    elif old.verdict is not None and current != previous:
        change = "regression"
    else:
        change = "unchanged"
    return {"class": classification(strict), "baseline_class": classification(old),
            "baseline_failing": old.failing_request, "change": change,
            "strict_missing": strict.verdict is None, "rust_missing": rust.verdict is None,
            "disagreement": (current != (rust.verdict, rust.failing)
                             if strict.verdict is not None and rust.verdict is not None else None)}


def facts(answer: Answer, attempt: dict) -> dict:
    return {"outcome": answer.outcome, "verdict": answer.verdict, "failing": answer.failing,
            "requests": answer.requests, "detail": answer.detail, "exit": attempt["exit"],
            "timed_out": attempt["timed_out"], "wall_s": attempt["wall_s"], "peak_bytes": attempt["peak_bytes"]}


def reconcile(build: dict, expected: str, groups: dict[str, Cohort], parts: dict[int, dict]) -> dict:
    layout = build["plan"]["shards"]
    require(set(parts) == set(range(len(layout))), "missing or unexpected shard")
    rows: dict[str, dict[str, dict]] = {name: {} for name in groups}
    lookup = {(name, i.key): i for name, g in groups.items() for i in g.inventory.identities}
    for slot, assigned in enumerate(layout):
        part = parts[slot]
        require(set(part) == {"slot", "receipt", "rows"} and type(part["slot"]) is int and
                part["slot"] == slot and part["receipt"] == expected, "foreign shard receipt or slot")
        require([[r["snapshot"], r["identity"]] for r in part["rows"]] == assigned,
                f"missing, foreign or repeated identity in shard {slot}")
        for entry in part["rows"]:
            name, key = entry["snapshot"], entry["identity"]
            identity = lookup[name, key]
            require(set(entry) == {"snapshot", "identity", "source", *LIMITS} and
                    entry["source"] == identity.source_sha256 and key not in rows[name], "duplicate or wrong source")
            answers = {p: replay(identity, p, entry[p], build["installation"], groups[name].inventory.revision)
                       for p in LIMITS}
            rows[name][key] = {"identity": key, "source_sha256": identity.source_sha256, "slot": slot,
                               **compare(groups[name].baseline[key], answers["strict"], answers["rust"]),
                               **{p: facts(answers[p], entry[p]) for p in LIMITS}}
    for name, group in groups.items():
        require(set(rows[name]) == set(group.baseline), "incomplete snapshot")
    return rows


def summary(rows: dict[str, dict]) -> dict:
    counts = Counter(r["class"] for r in rows.values())
    return {"identities": len(rows), "outcomes": {c: counts[c] for c in CLASSES},
            "gains": sorted(k for k, r in rows.items() if r["change"] == "gain"),
            "regressions": sorted(k for k, r in rows.items() if r["change"] == "regression"),
            "rust_invalid_evidence": sorted(k for k, r in rows.items()
                                            if r["rust"]["outcome"] == Outcome.VERIFIER_FAILURE),
            "installation_failures": sorted(k for k, r in rows.items()
                                            if r["strict"]["outcome"] == Outcome.UNAVAILABLE or
                                            r["strict"]["detail"].startswith("report contract,")),
            **{flag: sorted(k for k, r in rows.items() if r[flag])
               for flag in ("disagreement", "rust_missing", "strict_missing")},
            "warm": {p: {"wall_s": round(sum(r[p]["wall_s"] for r in rows.values()), 3),
                         "peak_bytes": max(r[p]["peak_bytes"] for r in rows.values())} for p in LIMITS}}


def save(path: Path, value: Any) -> None:
    path.write_text(public(canonical(value).decode()) + "\n")


def gather(incoming: Path, evidence: Path, attempt: str) -> None:
    # Keep artifact directories separate until duplicate and digest checks pass.
    for folder in sorted(incoming.glob("*")):
        match = re.fullmatch(r"strict-([0-9]+)-shard-([0-9]+)-([0-9a-f]{64})", folder.name)
        require(match is not None and match[1] == attempt, "foreign shard artifact")
        path = folder / f"shard-{match[2]}.json"
        require(list(folder.iterdir()) == [path] and path.is_file() and not path.is_symlink(),
                "foreign artifact contents")
        data = path.read_bytes()
        require(sha256(data) == match[3], "shard digest mismatch")
        target = evidence / path.name
        require(not target.exists(), "duplicate shard artifact")
        target.write_bytes(data)


def index(evidence: Path) -> dict[str, str]:
    return {p.name: sha256(p.read_bytes()) for p in sorted(evidence.iterdir())}


def report(build: dict, expected: str, evidence: Path, out: Path, groups: dict[str, Cohort],
           shard_status: str = "success") -> None:
    layout = build["plan"]["shards"]
    measured(build["cold"]["wall_s"], build["cold"]["peak_bytes"])
    files = {i: evidence / f"shard-{i}.json" for i in range(len(layout))}
    missing = [i for i, path in files.items() if not path.is_file()]
    if missing:
        for slot in missing:
            print(f"Invalid aggregate. Shard {slot} missing. Unaccounted identities: {layout[slot]}")
    require(not missing and set(evidence.iterdir()) == {*files.values(), evidence / "receipt.json"},
            "missing or unexpected shard files")
    require(shard_status == "success", "at least one verification job failed")
    parts = {i: json.loads(public(path.read_text()), object_pairs_hook=unique) for i, path in files.items()}
    rows = reconcile(build, expected, groups, parts)
    out.mkdir()
    save(out / "digests.json", index(evidence))
    evidence_hash = sha256((out / "digests.json").read_bytes())
    lines = ["## Strict installation acceptance", "", f"Revision `{build['session']['revision']}`",
             f"Receipt SHA-256 `{expected}`", "", f"Evidence index SHA-256 `{evidence_hash}`", "",
             f"Cold build {build['cold']['wall_s']} s, peak {build['cold']['peak_bytes']} bytes."]
    timings = {}
    for name, data in rows.items():
        totals = summary(data)
        save(out / f"{name}.json", {**build["plan"]["inventories"][name], "receipt": expected,
                                   "snapshot": name, "summary": totals, "rows": data})
        timings[name] = {"inventory": groups[name].digest,
                         "seconds": {k: max(1, math.ceil(sum(r[p]["wall_s"] for p in LIMITS)))
                                     for k, r in data.items()}}
        lines.extend(["", f"### {name} ({len(data)})", "", "| Measure | Count |", "|---|---:|"])
        lines.extend(f"| {label} | {n} |" for label, n in totals["outcomes"].items())
        lines.extend(f"| {key} | {len(totals[key])} |" for key in
                     ("gains", "regressions", "disagreement", "rust_missing", "strict_missing",
                      "rust_invalid_evidence", "installation_failures"))
        lines.append("")
        for path, cost in totals["warm"].items():
            lines.append(f"Warm {path} {cost['wall_s']} s summed, peak {cost['peak_bytes']} bytes.\n")
    save(out / "hosted-times.json", timings)
    (out / "summary.md").write_text(public("\n".join(lines) + "\n"))


def main(args: list[str]) -> None:
    if args == ["accept"]:
        reports = Path(os.environ["RUNNER_TEMP"]) / "results/reports"
        for name in cohorts():
            totals = json.loads((reports / f"{name}.json").read_bytes())["summary"]
            require(not totals["installation_failures"], f"{name}: unavailable or invalid strict installation")
            require(not totals["rust_invalid_evidence"], f"{name}: invalid Rust evidence")
        return
    evidence, out, expected = Path(args[0]), Path(args[1]), args[2]
    groups = cohorts()
    path = evidence / "receipt.json"
    hosted_run = len(args) == 4 and args[3] == "hosted"
    if hosted_run:
        build = receipt(path, expected)
        gather(Path(os.environ["RUNNER_TEMP"]) / "incoming", evidence, build["session"]["attempt"])
    else:
        require(len(args) == 4 and sha256(path.read_bytes()) == expected, "wrong receipt")
        require(sha256(canonical(index(evidence)) + b"\n") == args[3], "evidence index mismatch")
        build = json.loads(path.read_bytes())
        require(build["session"]["revision"] == git("rev-parse", "HEAD").decode().strip() and
                build["plan"] == plan(groups, len(build["plan"]["shards"])), "wrong replay checkout")
    report(build, expected, evidence, out, groups, os.environ["SHARD_STATUS"] if hosted_run else "success")
    if hosted_run:
        with Path(os.environ["GITHUB_STEP_SUMMARY"]).open("a") as stream:
            stream.write((out / "summary.md").read_text())


if __name__ == "__main__":
    main(sys.argv[1:])
