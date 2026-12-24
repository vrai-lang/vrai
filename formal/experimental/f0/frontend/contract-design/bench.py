"""Time fresh Lean processes. Warm jobs reuse only model-independent imports."""
import csv
import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
from time import perf_counter_ns

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
ENTRY = "spock/specs/lost_update.spock"
GROUPS = (
    ("../../../../Surface/Surface", "Syntax Json"),
    ("../../../scope", "ScopeIdentity"),
    ("../../../semantics", "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemQuote"),
    ("../../../f0029", "B0V1Inventory"),
    ("../..", "F0Graph F0Input"),
    ("../admission", "Frontend Admission Projection Compatibility"),
    ("../modules", "ModuleScope ModuleWalk ModuleResolve"),
    ("../models", "ModelCompose"),
    ("../census/integrated", "Integrated"),
    ("../loading", "LoadingPlan LoadingFrame LoadingBounds LoadingStart"),
    ("../semantics", "SemEvalMatch SemSystemV2 ExpandedMatch ExpandedSystem CanonicalEval"),
    ("../canonical", "Canonical CanonicalEngines"),
    ("../finite", "FiniteCheck FiniteSearch"),
    (".", "SourceStatement SourceFamily SourceAdapters"),
)


def graph(dump: Path) -> bytes:
    with (HERE / "../../census/files.tsv").open() as f:
        row = next(r for r in csv.DictReader(f, delimiter="\t") if r["entry"] == ENTRY)
    data, = subprocess.check_output([dump, ENTRY], cwd=ROOT, timeout=90).splitlines()
    if (hashlib.sha256((ROOT / ENTRY).read_bytes()).hexdigest() != row["source_sha256"]
            or hashlib.sha256(data).hexdigest() != row["graph_sha256"]
            or json.loads(data)["entry"] != ENTRY):
        raise ValueError("corpus drift")
    return data


def build(lean: Path, lib: Path, job: Path, name: str) -> int:
    with (job / f"{name}.log").open("wb") as log:
        start = perf_counter_ns()
        subprocess.run([lean, "-j1", "-s65536", "-M4096", "-DwarningAsError=true",
                        "-o", f"{name}.olean", f"{name}.lean"], cwd=job,
                       env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [job, lib]))),
                       check=True, timeout=90, stdout=log, stderr=subprocess.STDOUT)
        return perf_counter_ns() - start


def measure(out: Path, lean: Path, dump: Path) -> None:
    data = graph(dump)
    template = (HERE / "../finite/Witness.lean.in").read_text().replace("@fuel@", "512")
    out.mkdir()
    with (out / "times.tsv").open("w") as stream:
        writer = csv.writer(stream, delimiter="\t", lineterminator="\n")
        writer.writerow(["model", "run", "imports_ms", "proposal_ms", "verify_ms", "audit_ms", "total_ms"])
        for model, count, failure in (("one_proc", 3, None), ("two_procs", 5, {"predicateFalse": {"slot": 0}})):
            lib = out / model / "lib"
            (lib / "Surface").mkdir(parents=True)
            cold = 0
            for directory, names in GROUPS:
                for name in names.split():
                    module = "Surface/" + name if directory.endswith("/Surface") else name
                    shutil.copyfile(HERE / directory / f"{name}.lean", lib / f"{module}.lean")
                    cold += build(lean, lib, lib, module)
            for run in ("cold", "warm1", "warm2"):
                job = lib.parent / run
                job.mkdir()
                (job / "graph.json").write_bytes(data)
                (job / "Witness.lean").write_text(template.replace("@model@", model))
                for name in ("Verify.lean", "Audit.lean"):
                    shutil.copyfile(HERE / name, job / name)
                times = [cold if run == "cold" else 0]
                times.extend(build(lean, lib, job, name) for name in ("Witness", "Verify", "Audit"))
                witness = json.loads((job / "candidate.json").read_text())
                if witness["failure"] != failure or len(witness["states"]) != count or witness["omitted"]:
                    raise ValueError(f"unexpected result for {model}")
                writer.writerow([model, run, *(f"{t/1e6:.2f}" for t in [*times, sum(times)])])
                stream.flush()


if __name__ == "__main__":
    measure(*(Path(arg).absolute() for arg in sys.argv[1:]))
