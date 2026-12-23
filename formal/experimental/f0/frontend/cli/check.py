"""Experimental source safety checks. Only model-independent Lean modules are cached."""
from collections.abc import Callable
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import shutil
import signal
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
    ("../canonical", "Canonical CanonicalAgreement CanonicalEngines CanonicalQuote"),
    ("../finite", "FiniteCheck ExpandedCheck BoundCheck BoundData BoundSearch BoundAudit"),
    ("../contract-design", "SourceStatement SourceFamily SourceAdapters"),
    ("../v11", "V11Value V11Core V11Elab V11Admit V11System V11Replay V11Constrain V11Agree V11Quote V11Cert "
               "V11Witness V11Search V11Audit"),
    ("../statement_v11", "SourceStatementV11"),
    ("../../generic", "TupleIR TupleRead TupleProof TupleDischarge TupleMap MapRead MapProof MapDischarge "
                      "TupleEnum TupleEnumProof TupleBatch TupleScatter TupleScatterProof "
                      "TupleTimer TupleTimerProof TupleSymbolic"),
    ("../census/induction", "CanonicalInduction"),
    ("../v11_cert", "V11Fast V11FastC V11Slice V11Span V11Load V11Induct V11Hint"),
    (".", "Report PilotData Pilot Select Release"),
)
SOURCES = {("Surface/" if directory.endswith("/Surface") else "") + name:
           HERE / directory / f"{name}.lean" for directory, names in GROUPS for name in names.split()}


# CPU seconds that one Lean process may use.
LIBRARY_SECONDS, JOB_SECONDS = 45, 120
# At most this many Lean processes at once, for the library and for parts of a search tree.
WORKERS = min(4, os.cpu_count() or 1)
# Slices and spans stay below 1 GB each, so more of them fit. This leaves some cores alone.
SMALL = max(1, min(12, (os.cpu_count() or 1) * 3 // 4))
# Rough kernel seconds per millisecond of search, and the seconds one part
# should take. They only divide the kernel's work, into at most 2 ** DEPTH parts.
KERNEL_RATE = 0.03
PART_SECONDS = 2.5
SPAN_SECONDS = 1.0
DEPTH = 6
HEAD = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300
namespace Job
open F0.V11 SourceStatementV11
"""

# How a job ends whose proposal is no closure or no trace.
UNPROVED = re.compile(r"(Subject|Bound|Part\d*|Verify) failed|no closure: .*", re.S)


class Refusal(Exception):
    pass


def compiler() -> Path:
    # Resolve the repository toolchain before entering any job directory.
    return Path(subprocess.check_output(["elan", "which", "lean"], cwd=SURFACE,
                                        timeout=10, text=True).strip()).resolve(strict=True)


def schedule(deps: dict[str, set[str]], run: Callable[[str], None], workers: int) -> None:
    """Run each name once its needs are done. The first failure stops the rest."""
    order = TopologicalSorter(deps)
    order.prepare()
    with ThreadPoolExecutor(workers) as pool:
        running = {}
        try:
            while order.is_active():
                for name in order.get_ready():
                    running[pool.submit(run, name)] = name
                for done in wait(running, return_when=FIRST_COMPLETED).done:
                    done.result()
                    order.done(running.pop(done))
        finally:
            for waiting in running:
                waiting.cancel()


def compile_module(lean: Path, lib: Path, job: Path, name: str) -> None:
    env = {"LEAN_PATH": str(lib) if job == lib else os.pathsep.join(map(str, (lib, job)))}
    # The library is checked in, so its needs are known. A model's are not.
    memory = 4096 if job == lib else 8192
    cmd = [lean, "-j1", "-s65536", f"-M{memory}", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    # The budget is CPU time, so that a busy host changes no result. Elapsed time only stops a
    # process that hangs.
    seconds = LIBRARY_SECONDS if job == lib else JOB_SECONDS
    timeout = 20 * seconds
    if job != lib:
        # The optional override can only reduce the time that a phase may take.
        timeout = min(timeout, max(1, int(os.getenv("SPOCK_SOURCE_TIMEOUT_MS", str(1000 * timeout)))) / 1000)
    limited = ["/bin/sh", "-c", 'ulimit -t "$0" && exec "$@"', str(seconds), *cmd]
    with (job / (name + ".log")).open("wb") as log:
        code = subprocess.run(limited, cwd=job, env=env, timeout=timeout, stdout=log,
                              stderr=subprocess.STDOUT).returncode
    if code == -signal.SIGXCPU:
        raise subprocess.TimeoutExpired(cmd, seconds)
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
    def one(name: str) -> None:
        compile_module(lean, lib, lib, name)
        (lib / (name + ".log")).unlink()

    # Lean itself rejects a missing import, so this scan only orders the work.
    schedule({name: {m.replace(".", "/") for m in re.findall(
        r"^import (\S+)", (lib / (name + ".lean")).read_text(), re.M)} & SOURCES.keys() for name in SOURCES},
        one, WORKERS)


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
        "hint.json": json.dumps(request.get("hint")).encode(),
        "engine.json": json.dumps(request.get("engine")).encode(),
        "Propose.lean": (HERE / "Propose.lean").read_bytes(),
        "Audit.lean": (HERE / "Audit.lean").read_bytes(),
    }
    for name, data in inputs.items():
        (job / name).write_bytes(data)
    return inputs


def turns(depth: int) -> list[str]:
    """Every path of `depth` turns from the root of a tree, `0` for left."""
    return [format(i, f"0{depth}b") if depth else "" for i in range(2 ** depth)]


FAST = "theorem bound : Bound subject model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
BOUND = {False: "theorem bound : Bound subject model scope context.base := ⟨kernel_rfl%, kernel_rfl%⟩\n",
         True: "theorem bound : BoundC subject model scope context := ⟨kernel_rfl%, kernel_rfl%⟩\n"}
CLAIM = """theorem verified : Claim subject model scope% slots% (pendingOf subject model) ({outcome}) :=
  claim (coverage := scope) kernel_rfl% ({proof})
"""


def closure(plan: dict) -> tuple[str, dict[str, str], str]:
    """A closed state set as a search tree: definitions, one theorem per subtree, and the join."""
    depth = 0
    while (plan["ms"] * KERNEL_RATE / 2 ** depth > PART_SECONDS and plan["states"] > 2 ** (depth + 2)
           and depth < DEPTH):
        depth += 1
    # A model with constraints must also admit each state, and may exclude only sound ones.
    clean, node, check, good, first, proof = (
        ("CleanC context", "CleanC.node", "Tree.every (goodC context t)", "goodC context", "startsC context t",
         "safeC bound starts c") if plan["constrained"] else
        ("Clean context.base", "Clean.node", "clean context.base t", "good context.base",
         "context.base.starts.all t.has", "safeC_of_safe (safe bound starts c)"))
    inner = [at for d in reversed(range(depth)) for at in turns(d)]
    data = "".join(f'def t{at} : Tree := subtree% "cert.json" "{at}"\n' for at in turns(depth))
    data += "".join(f'def v{at} : V := treeroot% "cert.json" "{at}"\n'
                    f"def t{at} : Tree := .node t{at}0 v{at} t{at}1\n" for at in inner)
    data += f"theorem starts : {first} = true := kernel_rfl%\n"
    parts = {f"Part{at}": f"theorem c{at} : {clean} t t{at} := (kernel_rfl% : {check} t{at} = true)\n"
             for at in turns(depth)}
    join = "".join(f"theorem c{at} : {clean} t t{at} := {node} c{at}0 "
                   f"(kernel_rfl% : {good} t v{at} = true) c{at}1\n" for at in inner)
    return data, parts, join + CLAIM.format(outcome=".safe", proof=proof)


def slices(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A closure whose successors have known slots: modules by name, with what each one needs."""
    depth, paths = plan["depth"], turns(plan["depth"])
    joins = "".join(f"theorem c_{at} : Covered program t_ t_{at} := Covered.node c_{at}0 s_{at} c_{at}1\n"
                    for d in reversed(range(depth)) for at in turns(d))
    table, proof = 'table "cert.json"\n', joins + (
        'theorem starts : hits t_ program.starts (starts% "starts.json") = true := kernel_rfl%\n' +
        CLAIM.format(outcome=".safe", proof="safeC_of_safe (F0.V11.Fast.safe bound starts c_)"))
    if depth == 0:
        return {"Verify": (set(), table + FAST + 'slice "slots_.json" ""\n' + proof)}
    count = min(SMALL, len(paths))
    firsts = [i * len(paths) // count for i in range(count + 1)]
    modules = {"Subject": (set(), table), "Bound": ({"Subject"}, FAST)}
    for i, (a, b) in enumerate(zip(firsts, firsts[1:])):
        modules[f"Slots{i}"] = (set(), f"run_cmd do Select.slots (← Report.model) {depth} {a} {b - a}\n")
        for at in paths[a:b]:
            modules[f"Part{at}"] = ({"Subject", f"Slots{i}"}, f'slice "slots_{at}.json" "{at}"\n')
    modules["Verify"] = ({"Bound"} | {f"Part{at}" for at in paths}, proof)
    return modules


TRACE = """def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
"""


def spans(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A trace in spans of consecutive steps, joined end to end."""
    steps = plan["states"] - 1
    count = max(1, min(SMALL, steps, round(plan["ms"] * KERNEL_RATE / SPAN_SECONDS)))
    cuts = [i * steps // count for i in range(count + 1)]
    parts = {f"Part{i}": f"theorem span{i} : Span program trace {a} {b - a} := "
                         f"span (ns := placesOf% {a} {b - a}) kernel_rfl%\n"
             for i, (a, b) in enumerate(zip(cuts, cuts[1:]))}
    joined = "span0"
    for i, (a, b) in list(enumerate(zip(cuts, cuts[1:])))[1:]:
        joined = f"(Span.join (n := {a}) (k := {b - a}) {joined} span{i})"
    proof = CLAIM.format(outcome=".violation trace failure", proof="violationC_of_violation "
                         f"(replayed (n := {steps}) bound {joined} kernel_rfl% kernel_rfl%)")
    if count == 1:
        return {"Verify": (set(), TRACE + FAST + parts["Part0"] + proof)}
    return {"Subject": (set(), TRACE), "Bound": ({"Subject"}, FAST),
            **{name: ({"Subject"}, body) for name, body in parts.items()},
            "Verify": ({"Bound", *parts}, proof)}


def counterexample(plan: dict) -> str:
    return TRACE + CLAIM.format(outcome=".violation trace failure", proof="violationC bound kernel_rfl%" if plan["constrained"]
                   else "violationC_of_violation (violation bound kernel_rfl%)")


def prove(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> None:
    """Compile Verify. The plan only decides how to divide the kernel's work."""
    def emit(name: str, text: str) -> None:
        inputs[name + ".lean"] = text.encode()
        (job / (name + ".lean")).write_bytes(inputs[name + ".lean"])

    plan = json.loads((job / "plan.json").read_bytes())
    if plan["semantics"] == "v1.0.1":
        emit("Verify", (HERE / "Symbolic.lean").read_text())
        return compile_module(lean, lib, job, "Verify")
    wrap = lambda body: f"{HEAD}{body}end Job\n"  # noqa: E731
    subject = (HERE / "Subject.lean").read_text()
    if plan["route"] != "whole":
        modules = slices(plan) if plan["route"] == "slots" else spans(plan)
        # `V11Slice` writes its terms about a constant of this name. No constraints, no context.
        whole = "def context : Context := contextOf%\n"
        if subject.count(whole) != 1:
            raise Refusal("subject template")
        subject = subject.replace(whole, "def _root_.program : Program := programOf%\n")
        opened = "open F0.V11.Fast\n" if plan["route"] == "slots" else ""
        for name, (needs, body) in modules.items():
            if name.startswith("Slots"):
                emit(name, "import Select\n" + body)
                continue
            # The first module holds the inputs. The others import what they need of the rest.
            head = "".join(f"import {need}\n" for need in sorted(needs) if not need.startswith("Slots"))
            emit(name, (head or subject) + wrap(opened + body))
        return schedule({name: needs for name, (needs, _) in modules.items()},
                        lambda name: compile_module(lean, lib, job, name), SMALL)
    data, parts, join = closure(plan) if plan["safe"] else ("", {}, counterexample(plan))
    data = BOUND[plan["constrained"]] + data
    if len(parts) <= 1:
        emit("Verify", subject + wrap(data + "".join(parts.values()) + join))
        return compile_module(lean, lib, job, "Verify")
    emit("Subject", subject + wrap(data))
    for name, body in parts.items():
        emit(name, "import Subject\n" + wrap(body))
    emit("Verify", "".join(f"import {name}\n" for name in parts) + wrap(join))
    compile_module(lean, lib, job, "Subject")
    with ThreadPoolExecutor(WORKERS) as pool:
        running = [pool.submit(compile_module, lean, lib, job, name) for name in parts]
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
    projected, constrained = bool(scope["omitted"]), bool(scope["constraints"])
    if (scope["pending"] and not projected) or (projected and inputs["consent"] != b"yes"):
        raise Refusal("projection consent required")
    if constrained and packet["semantics"] != "v1.1":
        raise Refusal("hidden constraints")
    if packet["semantics"] == "v1.1" and packet["strategy"] == "replay" and packet["states"] > 0:
        engine = "finite"
    elif packet["semantics"] == "v1.0.1" and packet["failure"] is None:
        engine = "induction"
    else:
        raise Refusal("strategy mismatch")
    result = dict(engine=engine, semantics=packet["semantics"], scope=scope)
    if packet["failure"] is not None:
        return dict(result, status="refuted", failure=packet["failure"], states=packet["states"])
    if projected:
        return dict(result, status="verified-projected")
    if constrained:
        return dict(result, status="verified-full-constrained")
    del result["scope"]
    return dict(result, status="verified-full")


def check(request: dict) -> dict:
    lean = compiler()
    lib = library(lean)
    result = attempt(lean, lib, request)
    # What the engine proposed is only a shortcut. Without a proof Lean searches as if there were none.
    if (request.get("hint") is None and request.get("engine") is not None
            and UNPROVED.fullmatch(result.get("reason") or "")):
        return attempt(lean, lib, dict(request, engine=None))
    return result


def attempt(lean: Path, lib: Path, request: dict) -> dict:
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
            if request.get("hint") is not None and UNPROVED.fullmatch(reason):
                reason = "hint rejected: no proof"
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
