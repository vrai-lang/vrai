"""Experimental source safety checks. Only model-independent Lean modules are cached."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
SURFACE = HERE.parents[3] / "Surface"
GROUPS = (
    ("../../../../Surface/Surface", "Syntax Json"),
    ("../../../scope", "ScopeIdentity"),
    ("../../../semantics", "SemObservation SemValue SemFrame SemEval SemSystem SemCheck SemQuote"),
    ("../../../f0029", "B0V1Inventory"),
    ("../..", "F0Graph F0Input F0Fragment F0Induction F0Obligations F0Discharge"),
    ("../admission", "Frontend Admission Projection Compatibility"),
    ("../modules", "ModuleScope ModuleWalk ModuleResolve"),
    ("../models", "ModelCompose"),
    ("../census/integrated", "Integrated"),
    ("../loading", "LoadingPlan LoadingFrame LoadingBounds LoadingStart"),
    ("../semantics", "SemEvalMatch SemSystemV2 ExpandedMatch ExpandedSystem CanonicalEval"),
    ("../canonical", "Canonical CanonicalEngines CanonicalQuote"),
    ("../finite", "FiniteCheck ExpandedCheck BoundCheck BoundData BoundIndex Chunks BoundSearch BoundAudit"),
    ("../contract-design", "SourceStatement SourceFamily SourceAdapters"),
    ("../../generic", "TupleIR TupleRead TupleProof TupleDischarge TupleMap MapRead MapProof MapDischarge "
                      "TupleEnum TupleEnumProof TupleBatch TupleScatter TupleScatterProof "
                      "TupleTimer TupleTimerProof TupleSymbolic"),
    ("../census/induction", "CanonicalInduction"),
    (".", "PilotData Pilot PilotSearch PilotAudit"),
)
SOURCES = {("Surface/" if directory.endswith("/Surface") else "") + name:
           HERE / directory / f"{name}.lean" for directory, names in GROUPS for name in names.split()}


# At most this many Lean processes at once, for the library and for slices.
WORKERS = min(4, os.cpu_count() or 1)
# Larger closures are replayed in slices of at most this many states.
SLICE = 24


class Refusal(Exception):
    pass


def compiler() -> Path:
    # Resolve the repository toolchain before entering any job directory.
    return Path(subprocess.check_output(["elan", "which", "lean"], cwd=SURFACE,
                                        timeout=10, text=True).strip()).resolve(strict=True)


def compile_module(lean: Path, lib: Path, job: Path, name: str) -> None:
    env = {"LEAN_PATH": str(lib) if job == lib else os.pathsep.join(map(str, (lib, job)))}
    # Match the canonical finite runner's replay budget. Search and audit keep 4 GiB.
    memory = 8192 if name == "Verify" else 4096
    cmd = [lean, "-j1", "-s65536", f"-M{memory}", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    timeout = 45
    if job != lib:
        # The optional override can only reduce the per-phase budget.
        timeout = min(45000, max(1, int(os.getenv("SPOCK_SOURCE_TIMEOUT_MS", "45000")))) / 1000
    with (job / (name + ".log")).open("wb") as log:
        code = subprocess.run(cmd, cwd=job, env=env, timeout=timeout, stdout=log,
                              stderr=subprocess.STDOUT).returncode
    if code:
        with (job / (name + ".log")).open("rb") as log:
            detail = log.read(8192)
        if any(s in detail for s in (b"heartbeats", b"out of memory", b"excessive memory consumption",
                                     b"recursion depth", b"stack overflow")):
            raise Refusal("resource limit")
        raise Refusal(f"{name} failed")


def digest(file: Path) -> str:
    if file.is_symlink() or not file.is_file():
        raise Refusal("stale cache")
    return sha256(file.read_bytes()).hexdigest()


def inventory(lib: Path, lean: Path) -> dict:
    if lib.is_symlink() or any(p.is_symlink() for p in lib.rglob("*")):
        raise Refusal("stale cache")
    files = {str(p.relative_to(lib)): digest(p) for p in lib.rglob("*") if p.is_file()}
    sources = {name: digest(path) for name, path in SOURCES.items()}
    if set(files) != {name + ext for name in sources for ext in (".lean", ".olean")} or any(
            files[name + ".lean"] != value for name, value in sources.items()):
        raise Refusal("stale cache")
    return {"compiler": str(lean), "binary": digest(lean), "files": files,
            "sources": sources}


def build(lean: Path, lib: Path) -> None:
    for name, src in SOURCES.items():
        shutil.copyfile(src, lib / (name + ".lean"))
    # Lean itself rejects a missing import, so this scan only orders the work.
    order = TopologicalSorter({name: {m.replace(".", "/") for m in re.findall(
        r"^import (\S+)", (lib / (name + ".lean")).read_text(), re.M)} & SOURCES.keys() for name in SOURCES})
    order.prepare()
    with ThreadPoolExecutor(WORKERS) as pool:
        running = {}
        try:
            while order.is_active():
                for name in order.get_ready():
                    running[pool.submit(compile_module, lean, lib, lib, name)] = name
                for job in wait(running, return_when=FIRST_COMPLETED).done:
                    name = running.pop(job)
                    job.result()
                    (lib / (name + ".log")).unlink()
                    order.done(name)
        finally:
            for job in running:
                job.cancel()


def library(lean: Path) -> Path:
    parent = Path.home() / ".cache/spock-source"
    parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    cache = parent / sha256(str(HERE).encode()).hexdigest()
    if not cache.exists():
        with tempfile.TemporaryDirectory(dir=parent) as tmp:
            stage = Path(tmp) / "build"
            lib = stage / "lib"
            (lib / "Surface").mkdir(parents=True)
            build(lean, lib)
            seal = inventory(lib, lean)
            (stage / "seal.json").write_text(json.dumps(seal))
            stage.rename(cache)
    lib = cache / "lib"
    if (cache.is_symlink() or not (cache / "seal.json").is_file()
            or json.loads((cache / "seal.json").read_text()) != inventory(lib, lean)):
        raise Refusal("stale cache")
    return lib


def stage(job: Path, request: dict) -> dict[str, bytes]:
    inputs = {
        "graph.json": json.dumps(request["graph"], ensure_ascii=False).encode(),
        "model": request["model"].encode(),
        "limit": str(request["limit"]).encode(),
        "consent": b"yes" if request["consent"] else b"no",
        "Propose.lean": (HERE / "Propose.lean").read_bytes(),
        "Audit.lean": (HERE / "Audit.lean").read_bytes(),
    }
    for name, data in inputs.items():
        (job / name).write_bytes(data)
    return inputs


def prove(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> None:
    """Compile Verify. The candidate only decides how to divide the kernel's work."""
    def emit(name: str, text: str) -> None:
        inputs[name + ".lean"] = text.encode()
        (job / (name + ".lean")).write_bytes(inputs[name + ".lean"])

    subject, slice_, verify = ((HERE / f"{n}.lean").read_text() for n in ("Subject", "Slice", "Verify"))
    witness = json.loads((job / "candidate.json").read_bytes())
    count = len(witness["states"]) if witness and witness["failure"] is None else 0
    if count <= SLICE:
        emit("Verify", subject + verify)
    else:
        width = min(SLICE, -(-count // 4))
        parts = range(0, count, width)
        emit("Subject", subject)
        for i in parts:
            emit(f"Slice{i}", slice_.replace("@first@", str(i)).replace("@width@", str(min(width, count - i))))
        emit("Verify", "import Subject\n" + "".join(f"import Slice{i}\n" for i in parts) + verify)
        compile_module(lean, lib, job, "Subject")
        with ThreadPoolExecutor(WORKERS) as pool:
            running = [pool.submit(compile_module, lean, lib, job, f"Slice{i}") for i in parts]
            try:
                for part in running:
                    part.result()
            finally:
                for part in running:
                    part.cancel()
    compile_module(lean, lib, job, "Verify")


def scope_at(job: Path) -> dict:
    scope = json.loads((job / "scope.json").read_bytes())
    # Lean's product associates to the right. Expose each obligation as
    # [position, target path, mapping path] alongside the setting list.
    scope["pending"] = [[i, target, mapping] for i, (target, mapping) in scope["pending"]]
    return scope


def inspect_job(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> dict:
    compile_module(lean, lib, job, "Audit")
    raw = (job / "audited.json").read_bytes()
    if raw != (job / "packet.json").read_bytes() or any(
            (job / name).read_bytes() != data for name, data in inputs.items()):
        raise Refusal("evidence drift")
    packet = json.loads(raw)
    if packet["model"] != inputs["model"].decode() or packet["scope"] != json.loads(
            (job / "scope.json").read_bytes()):
        raise Refusal("selection drift")
    scope = scope_at(job)
    projected = bool(scope["omitted"])
    if (scope["pending"] and not projected) or (projected and inputs["consent"] != b"yes"):
        raise Refusal("projection consent required")
    witness = packet["witness"]
    if packet["strategy"] == "finite":
        if not witness or witness["policy"] != "canonical-finite/1":
            raise Refusal("noncanonical evidence")
        if witness["failure"] is not None:
            return dict(status="refuted", engine="finite", scope=scope,
                        failure=witness["failure"], states=len(witness["states"]))
        engine = "finite"
    elif packet["strategy"] in ("dispatch", "tuple", "map", "scatter", "timer") and witness is None:
        engine = "induction"
    else:
        raise Refusal("strategy mismatch")
    if projected:
        return dict(status="verified-projected", engine=engine, scope=scope)
    return dict(status="verified-full", engine=engine)


def check(request: dict) -> dict:
    lean = compiler()
    lib = library(lean)
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        inputs = stage(job, request)
        try:
            compile_module(lean, lib, job, "Propose")
            prove(lean, lib, job, inputs)
            return inspect_job(lean, lib, job, inputs)
        except subprocess.TimeoutExpired:
            scope = scope_at(job) if (job / "scope.json").exists() else None
            return dict(status="unverified", reason="resource timeout", scope=scope)
        except Refusal as error:
            reason = (job / "refusal").read_text() if (job / "refusal").exists() else str(error)
            scope = scope_at(job) if (job / "scope.json").exists() else None
            return dict(status="unverified", reason=reason, scope=scope)


def main() -> None:
    try:
        result = check(json.load(sys.stdin))
    except Refusal as error:
        result = dict(status="unverified", reason=str(error))
    except subprocess.TimeoutExpired:
        result = dict(status="unverified", reason="resource timeout")
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError):
        result = dict(status="unverified", reason="checker unavailable or malformed evidence")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
