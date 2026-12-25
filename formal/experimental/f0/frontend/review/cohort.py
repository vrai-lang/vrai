"""Recheck the Wave 5 applications independently of the model-free profile pins."""

from collections import Counter
from concurrent.futures import ThreadPoolExecutor
import csv
import json
import os
import runpy
from pathlib import Path
import shutil
import subprocess
import sys

from packet import HERE, LEAN, digest

sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402

CENSUS = HERE.parent / "census/unified/unified.tsv"


def cohort() -> dict[int, dict[str, str]]:
    with CENSUS.open() as stream:
        rows = {
            i: r
            for i, r in enumerate(csv.DictReader(stream, delimiter="\t"))
            if r["distinct_canonical_outcome"] != "-"
        }
    counts = Counter((r["safety_scope"], r["distinct_canonical_outcome"]) for r in rows.values())
    if (
        counts
        != {
            ("full", "safe"): 10,
            ("projected", "safe"): 32,
            ("full", "violation"): 2,
            ("projected", "violation"): 3,
        }
        or len({(r["entry"], r["model"]) for r in rows.values()}) != 47
    ):
        raise ValueError("changed Wave 5 cohort")
    return rows


def build(job: Path, libs: list[Path], module: str) -> None:
    path = os.pathsep.join(map(str, [job, *libs]))
    memory, limit = (8192, 45) if module == "Replay" else (4096, 90)
    with (job / f"{module}.log").open("w") as log:
        subprocess.run(
            [
                LEAN,
                "-j1",
                f"-M{memory}",
                "-s65536",
                "-DwarningAsError=true",
                "-o",
                module + ".olean",
                module + ".lean",
            ],
            check=True,
            cwd=job,
            stdout=log,
            stderr=subprocess.STDOUT,
            timeout=limit,
            env=dict(os.environ, LEAN_PATH=path),
        )


def libraries(packet: Path, evidence: Path) -> list[Path]:
    return [packet / "lib", evidence / "finite/lib", evidence / "induction/lib"]


def replay(out: Path, packet: Path, evidence: Path) -> None:
    rows = cohort()
    out.mkdir()
    hashes = {
        name: sha
        for sha, name in (
            line.split("  ", 1) for line in (evidence / "SHA256SUMS").read_text().splitlines()
        )
    }
    libs = libraries(packet, evidence)

    def check(i: int) -> None:
        row = rows[i]
        job = out / str(i)
        job.mkdir()

        def copy(rel: str) -> None:
            dst = Path(shutil.copyfile(evidence / rel, job / Path(rel).name))
            if digest(dst) != hashes[rel]:
                raise ValueError(rel)

        for name in ("Replay.lean", "graph.json", "candidate.json"):
            copy(f"finite/case{i}/{name}")
        graph = json.loads((job / "graph.json").read_text())
        if graph["entry"] != row["entry"] or row["model"] not in graph["models"]:
            raise ValueError(f"graph mismatch {i}")
        build(job, libs, "Replay")
        if row["induction_outcome"] == "canonical":
            for ext in ("lean", "json"):
                copy(f"induction/Proof{i}.{ext}")
            if digest(job / "graph.json") != digest(job / f"Proof{i}.json"):
                raise ValueError(f"induction graph mismatch {i}")
            build(job, libs, f"Proof{i}")
        apply(job, libs, row)

    with ThreadPoolExecutor(limited(2)) as pool:
        # Check the longest replays first to surface resource failures early.
        list(pool.map(check, sorted(rows, key=lambda i: -int(rows[i]["finite_replay_ms"]))))


def apply(job: Path, libs: list[Path], row: dict[str, str]) -> None:
    i = job.name
    symbolic = row["induction_outcome"] == "canonical"
    model = json.dumps(row["model"])
    settings = []
    if row["exclusions"] != "-":
        for raw in row["exclusions"].split(","):
            key, position = raw.split(":", 1)[0].split("@")
            settings.append(f"({json.dumps(key)}, {int(position)})")
    scope = (
        "(.Projected " + settings[0] + " [" + ", ".join(settings[1:]) + "])" if settings else ".Full"
    )
    if bool(settings) != (row["safety_scope"] == "projected"):
        raise ValueError(f"wrong scope {i}")
    pending = "[]" if row["pending_refinements"] == "-" else "context.plan.pending"
    full = "(by intro h; cases h)" if settings else "(fun _ => ⟨bound.2,rfl,rfl⟩)"
    failure = json.loads((job / "candidate.json").read_text())["failure"]
    violation = row["distinct_canonical_outcome"] == "violation"
    if violation != (failure is not None):
        raise ValueError(f"changed verdict {i}")
    outcome = (
        f"(.violation Job.witness.states (.predicateFalse {int(failure['predicateFalse']['slot'])}))"
        if violation
        else ".safe"
    )
    induction = (
        f"""theorem symbolic : Claim Job.subject {model} {scope} [] {pending} .safe :=
  fromCanonical bound (by decide +kernel) rfl {full} (List.cons_ne_nil _ _) rfl Proof{i}.safe"""
        if symbolic
        else ""
    )
    audit = (
        f"""auditBound ``Application.symbolic (``Proof{i}.safe :: ``F0.Canonical.preserveSafe :: common)"""
        if symbolic
        else ""
    )
    for module in ("Apply", "ApplicationAudit"):
        text = (HERE / f"{module}.lean.in").read_text()
        for key, value in {
            "imports": f"import Proof{i}" if symbolic else "",
            "model": model,
            "scope": scope,
            "pending": pending,
            "full": full,
            "outcome": outcome,
            "induction": induction if module == "Apply" else audit,
            "engine": "finiteViolation" if violation else "finiteSafe",
        }.items():
            text = text.replace(f"@{key}@", value)
        (job / f"{module}.lean").write_text(text)
        build(job, libs, module)
    print("checked", i, flush=True)


def summarize(out: Path) -> None:
    """Keep cohort evidence separate from the language inventory."""
    coverage = runpy.run_path(str(HERE.parent / "canonical/jobs.py"))["coverage"]
    with (HERE.parents[1] / "census/files.tsv").open() as stream:
        graphs = {r["entry"]: r["graph_sha256"] for r in csv.DictReader(stream, delimiter="\t")}
    with (out / "outcomes.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(
            [
                "case",
                "entry",
                "model",
                "scope",
                "omissions",
                "outcome",
                "states",
                "diagnosis",
                "finite",
                "induction",
            ]
        )
        for i, row in cohort().items():
            job = out / str(i)
            if digest(job / "graph.json") != graphs[row["entry"]]:
                raise ValueError(f"graph hash {i}")
            expected = "def scope : Coverage := " + coverage(row["exclusions"])
            if expected not in (job / "Replay.lean").read_text().splitlines():
                raise ValueError(f"coverage mismatch {i}")
            witness = json.loads((job / "candidate.json").read_text())
            detail = row["bound_detail"]
            if len(witness["states"]) != int(row["finite_states"]) or witness["failure"] != (
                None if detail == "-" else json.loads(detail)
            ):
                raise ValueError(f"changed witness {i}")
            audit = (job / "ApplicationAudit.log").read_text()
            counts = []
            for path in ["finite", "symbolic"]:
                if path == "symbolic" and row["induction_outcome"] != "canonical":
                    counts.append("-")
                    continue
                root = "Application." + path
                constants = dict(json.loads((job / f"{root}-constants.json").read_text()))
                imports = json.loads((job / f"{root}-imports.json").read_text())
                if ("Job.verified" in constants) != (path == "finite") or (
                    f"Proof{i}.safe" in constants
                ) != (path == "symbolic"):
                    raise ValueError(f"crossed proof paths {i} {path}")
                counts.append(f"{len(constants)}/{len(imports)}")
                if f"{root}: [propext, Classical.choice, Quot.sound]" not in audit:
                    raise ValueError(f"unexpected axiom report {i} {path}")
            writer.writerow(
                [
                    i,
                    row["entry"],
                    row["model"],
                    row["safety_scope"],
                    row["exclusions"],
                    row["distinct_canonical_outcome"],
                    row["finite_states"],
                    detail,
                    *counts,
                ]
            )
    if digest(out / "outcomes.tsv") != digest(HERE / "outcomes.tsv"):
        raise ValueError("Wave 5 outcomes changed")


if __name__ == "__main__":
    output, profile, evidence = (Path(arg).resolve() for arg in sys.argv[1:])
    if digest(profile / "proposal.json") != digest(HERE / "pins.json"):
        raise ValueError("unmatched language profile")
    replay(output, profile, evidence)
    summarize(output)
