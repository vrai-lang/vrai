"""Standalone kernel and audit controls. No receipt or driver is invoked."""
import sys

if not __debug__:
    sys.exit("empty initializer controls require unoptimized Python")

from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parents[2]
ROOT = HERE.parents[6]
DUMP = ROOT / "spock/target/gate/examples/surface_ast_dump"
GOAL = "GradeStatementV11"
MODULES = ("EmptyInitProof", "EmptyInitGrades", "EmptyInitAudit")


def refusals() -> None:
    for flag in ("-O", "-OO", "PYTHONOPTIMIZE=2"):
        flags = [] if flag.startswith("PYTHON") else [flag]
        env = os.environ.copy()
        env.pop("PYTHONOPTIMIZE", None)
        if not flags:
            env["PYTHONOPTIMIZE"] = "2"
        proc = subprocess.run([sys.executable, "-B", *flags, __file__, "pins"],
                              env=env, capture_output=True)
        if (proc.returncode != 1 or proc.stdout or
                proc.stderr != b"empty initializer controls require unoptimized Python\n"):
            raise SystemExit(f"{flag} did not refuse before checking inputs")
        print(f"{flag} refused (exit 1)")


def export(job: Path, entry: str, name: str) -> None:
    source = (HERE.parent / entry).relative_to(ROOT)
    raw = subprocess.check_output([DUMP, source], cwd=ROOT)
    graph = json.loads(raw)
    if graph.get("entry") != str(source) or "error" in graph or not graph.get("files"):
        raise SystemExit(f"invalid graph for {source}")
    if name == "graph" and any(v is not None for v in graph["lowered"].values()):
        raise SystemExit("empty initializer fixture failed to lower")
    (job / f"{name}.json").write_bytes(raw)
    print(f"{source} sha256={sha256((ROOT / source).read_bytes()).hexdigest()} "
          f"graph={sha256(raw).hexdigest()}", flush=True)


def main() -> None:
    if sys.argv[1:] == ["refusals"]:
        refusals()
        return
    if sys.argv[1:] not in (["pins"], ["run"]):
        raise SystemExit("expected refusals, pins or run")
    sys.path[:0] = [str(FRONTEND / "cli"), str(FRONTEND / "v11")]
    import check as cli
    import p1

    cli.pinned(*cli.GRADE)
    manifest = p1.STATEMENTS / p1.LISTS[GOAL]
    if json.loads(manifest.read_bytes())["modules"].get("EmptyInitStatementV11") != "new":
        raise SystemExit("grade closure does not pin the initializer statement")
    if "EmptyInitStatementV11.Claim" in cli.MANIFESTS:
        raise SystemExit("initializer proof registered as a driver statement")
    print("Checked the CLI grade closure with the driver inactive", flush=True)
    if sys.argv[1:] == ["pins"]:
        return

    with TemporaryDirectory() as tmp:
        work = Path(tmp)
        lib, job = work / "lib", work / "proof"
        (lib / "Surface").mkdir(parents=True)
        job.mkdir()
        lean = cli.compiler()
        print(subprocess.check_output([lean, "--version"], text=True).strip(), flush=True)
        try:
            cli.build(lean, lib)
        finally:
            for log in sorted(lib.rglob("*.log")):
                print(log.name, log.read_text(errors="replace"), flush=True)
        cli.inventory(lib, lean)
        # The CLI compiles beside its source. Give the independent P1
        # checker the exact compiler inputs in the layout it reads.
        for module in p1.closure([GOAL]):
            relative = Path(module.replace(".", "/") + ".lean")
            snapshot = work / "src" / relative
            snapshot.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(lib / relative, snapshot)
        p1.check(manifest, p1.found(work, GOAL), False)
        export(job, "empty_init/cases.spock", "graph")
        export(job, "assume/assume.spock", "assume")
        for name in MODULES:
            shutil.copyfile(HERE / f"{name}.lean", job / f"{name}.lean")
            print(f"Checking {name}", flush=True)
            subprocess.run([lean, "-j1", "-s65536", "-M8192", "-DwarningAsError=true",
                            "-o", f"{name}.olean", f"{name}.lean"], check=True, cwd=job,
                           env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, (lib, job)))))
        if (job / "grade.json").exists():
            raise SystemExit("standalone controls emitted a driver grade")
        print("Initializer, projected success, comparisons and proof audits passed. No grade released.")


if __name__ == "__main__":
    main()
