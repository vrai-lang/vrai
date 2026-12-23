"""Reconcile observations, named proof inventories and immutable inputs."""
from collections import Counter
import csv
from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

from audits import names
from jobs import HERE, REFUSED, rows

BASE = "0426480db98bbcd47a474e5803816398b74731c1"


def unchanged() -> None:
    root = HERE.parents[4]
    for relative in (
        "semantics/SemFrame.lean", "semantics/SemEval.lean",
        "b0dep/b0-v1-source/b0_safe.inventory", "b0dep/b0-v1-source/b0_bad.inventory",
    ):
        path = "formal/experimental/" + relative
        data = (root / path).read_bytes()
        if data != subprocess.check_output(["git", "show", f"{BASE}:{path}"], cwd=root):
            raise ValueError(f"base drift {path}")
        print("unchanged", path, sha256(data).hexdigest())


def verify(out: Path) -> None:
    with (out / "jobs.tsv").open() as f:
        jobs = list(csv.reader(f, delimiter="\t"))
    with (out / "CanonicalScan.log").open() as f:
        scan = [r[1:] for r in csv.reader(f, delimiter="\t") if r and r[0] == "ROW"]
    with (out / "LoadingScan.log").open() as f:
        expanded = [r[1:] for r in csv.reader(f, delimiter="\t") if r and r[0] == "ROW"]
    baseline = rows(HERE.parent / "census/unified/unified.tsv")
    for old, (entry, model, why, pending, starts, replay) in zip(baseline, expanded, strict=True):
        if (entry, model, starts) != (old["entry"], old["model"], old["starts"]):
            raise ValueError(f"expanded drift {entry}::{model}")
        if (replay == "ready") != (old["graph_load"] == "ready"):
            raise ValueError(f"prior drift {entry}::{model}")
    loaded = [r for r in baseline if int(r["starts"])]
    for old, (entry, model, result) in zip(loaded, scan, strict=True):
        key = (entry, model)
        expected = "match admission" if key in REFUSED else "ready"
        if key != (old["entry"], old["model"]) or result != expected:
            raise ValueError(f"canonical drift {key} {result}")
    counts = Counter(r[4] for r in jobs)
    if counts != {"compatible": 50, "initialized": 32, "refused": 2}:
        raise ValueError(counts)
    audited = 0
    for batch, expected_roots in names(out).items():
        lines = (out / f"Inspect{batch}.log").read_text().splitlines()
        checked = [line.split() for line in lines if line.startswith("CLEAN ")]
        if [r[1] for r in checked] != expected_roots:
            raise ValueError(f"audit drift {batch}")
        for _, root, n, m, *_ in checked:
            for suffix, size in (("constants", n), ("imports", m)):
                if len(json.loads((out / f"{root}.{suffix}").read_text())) != int(size):
                    raise ValueError(root)
            audited += 1
    with (out / "contexts.tsv").open("w") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(["entry", "model", "theorem", "coverage", "exclusions", "starts"])
        for batch, i, entry, model, outcome, exclusions, starts in jobs:
            scope = "full" if exclusions == "-" else "projected"
            if outcome == "refused":
                scope, starts = "refused", "0"
            writer.writerow([entry, model, f"{batch}.{outcome}{i}", scope, exclusions, starts])
    print("Kernel", counts, "audited roots", audited)
    print("Coverage", Counter(r["coverage"] for r in rows(out / "contexts.tsv")))
    unchanged()


if __name__ == "__main__":
    verify(Path(sys.argv[1]))
