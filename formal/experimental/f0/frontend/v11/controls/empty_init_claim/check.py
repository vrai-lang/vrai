"""Kernel, proof-dependency and initializer job controls. No state receipt is issued."""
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
    coverage = ROOT / "ci/language_coverage"
    commands = [
        ([__file__, "pins"], b"empty initializer controls require unoptimized Python\n"),
        ([FRONTEND / "cli/check.py", "--empty-init-grade"], b"initializer audit requires unoptimized Python\n"),
        ([coverage / "grades.py"], b"grade controls require unoptimized Python\n"),
        ([coverage / "test_grades.py"], b"grade controls require unoptimized Python\n"),
    ]
    for flag in ("-O", "-OO", "PYTHONOPTIMIZE=2"):
        flags = [] if flag.startswith("PYTHON") else [flag]
        env = os.environ.copy()
        env.pop("PYTHONOPTIMIZE", None)
        if not flags:
            env["PYTHONOPTIMIZE"] = "2"
        for command, reason in commands:
            proc = subprocess.run([sys.executable, "-B", *flags, *command], env=env,
                                  stdin=subprocess.DEVNULL, capture_output=True)
            if (proc.returncode, proc.stdout, proc.stderr) != (1, b"", reason):
                raise SystemExit(f"{command} did not refuse {flag} before checking inputs: {proc.stderr!r}")
        print(f"{flag} refused (exit 1) by all {len(commands)} entry points")


def request_controls(cli) -> None:
    request = dict(graph={"entry": "sample"}, model="base", hint=None, consent=True, limit=1)
    raw = json.dumps(request).encode()
    inputs = cli.initializer_inputs(raw)
    if (inputs["request"] != sha256(raw).hexdigest().encode() or inputs["model"] != b"base"
            or json.loads(inputs["graph.json"]) != request["graph"]):
        raise SystemExit("initializer input drift")
    for key, value in (("limit", 0), ("limit", True), ("consent", 1), ("consent", False),
                       ("model", ""), ("hint", {}), ("engine", {}), ("stateless", True)):
        try:
            cli.initializer_inputs(json.dumps(request | {key: value}).encode())
        except cli.Refusal:
            continue
        raise SystemExit(f"accepted wrong initializer request {key}={value}")
    print("Checked request bytes, projection consent, limits and absence of hints or engine evidence")


def swapped_job(cli, lean: Path, lib: Path, work: Path, source: Path) -> None:
    """Check the actual two job modules against another valid zero-candidate model."""
    job = work / "initializer"
    job.mkdir()
    request = dict(graph=json.loads(source.read_bytes()), model="empty", hint=None, consent=True, limit=10000)
    raw = json.dumps(request).encode()
    for name, content in cli.initializer_inputs(raw).items():
        (job / name).write_bytes(content)
    try:
        cli.compile_module(lean, lib, job, "EmptyInitGrade")
    except cli.Refusal:
        log = job / "EmptyInitGrade.log"
        if log.exists():
            print(log.read_text(errors="replace")[:3000], file=sys.stderr)
        raise
    # Even an internally consistent replacement request has to agree with the
    # imported theorem. Bypass the Python input check here to exercise Lean.
    other = cli.initializer_inputs(json.dumps(request | {"model": "shifted"}).encode())
    for name in ("model", "request"):
        (job / name).write_bytes(other[name])
    try:
        cli.compile_module(lean, lib, job, "Grade")
    except cli.Refusal as error:
        log = (job / "Grade.log").read_text(errors="replace")
        if str(error) != "Grade failed" or "type mismatch" not in log.lower() or (job / "grade.json").exists():
            raise SystemExit(f"unexpected initializer failure: {error}\n{log[:1500]}") from error
        print("Lean rejected the swapped initializer proof for a different model and position")
    else:
        raise SystemExit("accepted a swapped initializer theorem")
    marker = cli.MARKER
    try:
        cli.MARKER = work / "setup"
        cli.initializer_grade(raw)
    except FileExistsError:
        print("Refused a pre-existing initializer job")
    else:
        raise SystemExit("reused a stale initializer job")
    finally:
        cli.MARKER = marker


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
    print("Checked the CLI grade closure and unchanged receipt boundary", flush=True)
    request_controls(cli)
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
        swapped_job(cli, lean, lib, work, job / "graph.json")
        print("Initializer, projected success, comparisons and proof audits passed.")


if __name__ == "__main__":
    main()
