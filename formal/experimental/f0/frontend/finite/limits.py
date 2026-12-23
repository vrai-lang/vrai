"""Prove upper bounds on coverage for the unmodified Wave 5 statement."""
import csv
import json
import os
import shutil
import subprocess
from collections import Counter
from pathlib import Path

from canonical_finite import coverage
import run


def compile_job(directory: Path, module: str) -> None:
    with (directory / f"{module}.log").open("w") as log:
        subprocess.run([run.LEAN, "-j1", "-M4096", "-s65536", "-DwarningAsError=true",
                        "-o", f"{module}.olean", f"{module}.lean"], check=True,
                       stdout=log, stderr=subprocess.STDOUT, cwd=directory, timeout=180,
                       env=dict(os.environ, LEAN_PATH=f"{directory}:{run.OUT}/lib"))


def node_kinds(node, span):
    if isinstance(node, list):
        for child in node:
            yield from node_kinds(child, span)
    elif isinstance(node, dict):
        if node.get("span") == span and "kind" in node:
            yield next(iter(node["kind"])) if isinstance(node["kind"], dict) else node["kind"]
        for child in node.values():
            yield from node_kinds(child, span)


def scan(graphs, rows):
    d = run.OUT / "scan"
    d.mkdir()
    (d / "graphs").write_bytes(b"\n".join(graphs.values()) + b"\n")
    shutil.copy(run.HERE / "LimitScan.lean", d)
    compile_job(d, "LimitScan")
    data = [line.split("\t")[1:] for line in (d / "LimitScan.log").read_text().splitlines()
            if line.startswith("ROW\t")]
    if [(e, m) for e, m, _ in data] != [(r["entry"], r["model"]) for r in rows]:
        raise ValueError("canonical scan drift")
    return [reason for _, _, reason in data]


def classification(excluded: str) -> str:
    settings = {item.partition("@")[0] for item in excluded.split(",")}
    if not settings <= {"properties", "step_properties", "fairness", "refines",
                        "expect", "inductive", "symmetry"}:
        raise ValueError(excluded)
    if settings & {"properties", "step_properties", "fairness", "refines"}:
        return "out-of-profile"
    return "pinned exclusion"


def main() -> None:
    graphs = run.export()
    rows = run.table("../census/unified/unified.tsv")
    observations = scan(graphs, rows)
    jobs = []
    boundaries = []
    for i, row in enumerate(rows):
        reason = observations[i]
        kind = "-"
        starts = int(row["starts"])
        if row["reason"] == "construct: expression":
            lo, hi = map(int, reason.removeprefix("expression at ").split(".."))
            kind, = set(node_kinds(json.loads(graphs[row["entry"]]), dict(lo=lo, hi=hi)))
        if row["distinct_canonical_outcome"] != "-" and row["safety_scope"] == "projected":
            jobs.append((i, "projected"))
        elif (row["reason"] == "construct: expression" or row["finite_attempt"] == "refused"
              or row["finite_attempt"] == "unsupported" and reason.startswith(f"{starts}/{starts} ")):
            # Four models have clean starts and hit gaps only later.
            jobs.append((i, "blocked"))
        else:
            continue
        proof = jobs[-1][1]
        category = classification(row["exclusions"]) if proof == "projected" else "-"
        boundaries.append((i, row["entry"], row["model"], proof, category, row["exclusions"], reason, kind))
    counts = Counter(kind for _, kind in jobs)
    if counts != {"projected": 35, "blocked": 78}:
        raise ValueError(counts)
    for offset in range(0, len(jobs), 5):
        directory = run.OUT / f"limits{offset}"
        directory.mkdir()
        body = ["import BoundLimits", "import CanonicalEngines", "open Frontend.Limits F0.Canonical",
                "set_option Elab.async false", "set_option maxRecDepth 65536",
                "set_option maxHeartbeats 24000000"]
        audit = ["import Limits", "import BoundAudit"]
        for i, kind in jobs[offset:offset+5]:
            row = rows[i]
            (directory / f"{i}.json").write_bytes(graphs[row["entry"]])
            body.append(f'def g{i} : Surface.Graph := inputGraph% "{i}.json"')
            args = f'g{i} {json.dumps(row["model"])}'
            if kind == "blocked":
                body.append(f"theorem limit{i} (s : Coverage) : ¬ Safe {args} s ∧ "
                            f"∀ tr f, ¬ Violation {args} s tr f := noOutcome (by decide +kernel) s")
            else:
                scope = coverage(row["exclusions"])
                body.extend([f"theorem limit{i} : ¬ ∃ d, Bound {args} .full d := by",
                             f"  have ok : check {args} {scope} (fun _ => true) = true := by decide +kernel",
                             "  obtain ⟨_, b, _⟩ := checked ok", "  exact noFull b"])
            audit.append(f"run_cmd auditBound ``limit{i} [``F0.Canonical.read]")
        for name, lines in [("Limits", body), ("Audit", audit)]:
            (directory / f"{name}.lean").write_text("\n".join(lines) + "\n")
            compile_job(directory, name)
        print(offset, jobs[offset:offset+5], flush=True)
    with (run.OUT / "limits.tsv").open("x") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow("id entry model proof classification exclusions start_gaps_or_refusal expression".split())
        writer.writerows(boundaries)
    print(counts)


if __name__ == "__main__":
    main()
