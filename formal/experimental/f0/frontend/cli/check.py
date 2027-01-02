"""Experimental source safety checks. Only model-independent Lean modules are cached."""
import atexit
from collections.abc import Callable, Collection, Iterator
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from contextlib import ExitStack, contextmanager
import errno
import fcntl
from functools import partial
from graphlib import TopologicalSorter
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import signal
import subprocess
import sys
import tempfile
import threading
from time import monotonic, sleep
from typing import Literal, NamedTuple, TypeVar

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE.parents[1]))
from cache_build import CacheError, header_imports, sha256_file  # noqa: E402

SURFACE = HERE.parents[3] / "Surface"
GROUPS = (
    ("../../../../Surface/Surface", "Syntax Json"),
    ("../../../scope", "ScopeIdentity"),
    ("../../../semantics", "SemObservation SemValue SemFrame SemEval SemSystem SemQuote"),
    ("../../../f0029", "B0V1Inventory"),
    ("../..", "F0Graph F0Input"),
    ("../admission", "Frontend Admission Projection Compatibility"),
    ("../modules", "ModuleScope ModuleWalk ModuleResolve"),
    ("../models", "ModelCompose"),
    ("../census/integrated", "Integrated"),
    ("../loading", "LoadingPlan LoadingFrame LoadingBounds LoadingStart"),
    ("../semantics", "SemEvalMatch SemSystemV2 ExpandedMatch ExpandedSystem CanonicalEval"),
    ("../canonical", "Canonical CanonicalQuote"),
    ("../contract-design", "SourceStatement"),
    ("../v11", "V11Value V11Float V11FloatRound V11FloatWider V11FloatCodec V11FloatLiteral V11FloatWire "
               "V11FloatOps V11FloatOrder V11Core V11Elab V11Link V11Admit V11System V11Replay V11Constrain V11ConstrainCert "
               "V11Agree V11Quote V11Cert V11Witness V11Search V11Audit V11Step V11StepCert V11StepQuote "
               "V11Refine V11RefineCert V11RefineQuote V11RefineSearch V11Handle V11HandleCommit V11HandleRead "
               "V11HandleCert V11HandleQuote V11AssumeEval V11Assume V11AssumeCert V11AssumeRules V11AssumeQuote "
               "V11Specialize V11SpecializeRead V11SpecializeCert V11SpecializeQuote "
               "V11Temporal V11TemporalCert V11TemporalSplit V11TemporalQuote V11TemporalSearch V11TemporalLinear "
               "V11Compose V11ComposeCert V11ComposeQuote V11ComposeSearch "
               "V11FairRefine V11FairRefineCert V11FairRefineQuote V11FairRefineSearch "
               "V11LinkImports V11LinkImportsQuote V11Behavior V11BehaviorCert V11BehaviorQuote V11BehaviorSearch "
               "V11Orbit V11OrbitLaws V11OrbitEval V11OrbitOps V11OrbitTransport V11OrbitCert V11OrbitQuote "
               "V11OrbitSearch V11Ranking"),
    ("../v11_past", "V11Past V11PastCert V11PastQuote V11PastSearch"),
    ("../v11_past/fair_prefix", "V11PastPrefix FairPastStatementV11 FairPastCert FairPastQuote"),
    ("../v11_branch", "V11Branch V11BranchCert V11BranchQuote V11BranchSearch V11BranchWitness"),
    ("../v11_branch/symbolic", "BranchInduct FairReach FairReachCert FairReachSearch"),
    ("../v11", "ExcludedCert"),
    ("../v11_prob", "V11Chance V11ChanceCert V11Prob V11ProbCert V11ProbQuote V11ProbSearch"),
    ("../v11_recurrence", "V11Recurrence V11RecurrenceCert RecurrenceEvidence V11RecurrenceQuote"),
    ("../v11_confined", "V11Confined V11ConfinedCert V11ConfinedQuote V11ConfinedSearch V11ConfinedFast"),
    ("../v11_within_rank", "WithinRank"),
    ("../v11_ranked_map", "RankedMap SpecRank"),
    ("../statement_v11", "SourceStatementV11 StepStatementV11 RefineStatementV11 AssumeStatementV11 "
                         "ProgressStatementV11 SpecRankStatementV11 RecurrenceStatementV11 FairReachStatementV11 "
                         "ExcludedStatementV11 EmptyInitStatementV11 "
                         "LanguageStatementV11 TemporalStatementV11 ComposeStatementV11 FairRefineStatementV11 "
                         "BehaviorStatementV11 PlacedBehaviorStatementV11 OrbitStatementV11 RankingStatementV11 "
                         "PastStatementV11 BranchStatementV11 ProbStatementV11 ConfinedStatementV11 OmissionStatementV11 InductiveStatementV11 HiddenStatementV11 ContinuationStatementV11 GradeStatementV11"),
    ("../v11_cert", "V11Fast V11FastC V11Slice V11Span V11StepFast V11RefineFast V11Load V11Hint V11FastAudit "
                    "V11AssumeFast V11AssumeHint V11TemporalFast"),
    ("../v11_sym", "SymValue SymLinear SymEval SymSound SymTotal SymFrame SymCover SymCert SymStart SymInduct "
                   "SymEdge SymRefine SymRead SymAudit SymHint SymKeys KeyReplay KeyCycles"),
    ("../v11_rank", "RankSym RankAudit RankRefute RankHint"),
    ("../v11_sym", "SymSpan"),  # ProgressSplit
    ("../v11_recurrence", "V11RecurrenceSearch"),
    ("../v11_progress", "Progress ProgressSchedule ProgressRule ProgressWindow ProgressSym ProgressRead "
                        "ProgressGuard ProgressGuardHint ProgressBind ProgressProve ProgressSplit ProgressHint ProgressWindowSym "
                        "ProgressAudit"),
    ("../v11_past", "V11PastInduct V11PastSym V11PastBind V11PastPropose"),
    ("../v11_sym/synthesis", "Probe"),
    ("../v11_sym/auto", "Request"),
    ("../v11_ranked_map", "RankedMapCert RankedMapInput SpecRankAudit ProposeRankedMap"),
    (".", "Report SymReport KeyRequest KeyEvidence Select Release GradeRelease RecurrenceDriver FairPieces"),
)
# Only these claims can occur in a receipt. Wrappers are never standalone claims.
STATEMENTS = HERE.parent / "statement_v11"
MANIFESTS = {
    "AssumeStatementV11.Claim": "p1_assume.json",
    "BehaviorStatementV11.Claim": "p1_behavior.json",
    "BranchStatementV11.Claim": "p1_branch.json",
    "ComposeStatementV11.Claim": "p1_compose.json",
    "ComposeStatementV11.ImportClaim": "p1_compose.json",
    "ConfinedStatementV11.Claim": "p1_confined.json",
    "FairReachStatementV11.Claim": "p1_fair_reach.json",
    "ExcludedStatementV11.Claim": "p1_excluded_successor.json",
    "FairRefineStatementV11.Claim": "p1_fair_refine.json",
    "SpecRankStatementV11.Claim": "p1_spec_rank.json",
    "RecurrenceStatementV11.Claim": "p1_recurrence.json",
    "ProgressStatementV11.Claim": "p1_progress.json",
    "OrbitStatementV11.Claim": "p1_orbit.json",
    "PastStatementV11.Claim": "p1_past.json",
    "PlacedBehaviorStatementV11.Claim": "p1_placed_behavior.json",
    "ProbStatementV11.Claim": "p1_prob.json",
    "RankingStatementV11.Claim": "p1_ranking.json",
    "RefineStatementV11.Claim": "p1_refine.json",
    "SourceStatementV11.Claim": "p1.json",
    "StepStatementV11.Claim": "p1_step.json",
    "TemporalStatementV11.Claim": "p1_temporal.json"
}
OMISSION = ("OmissionStatementV11", "p1_omission.json")
INDUCTIVE = ("InductiveStatementV11", "p1_inductive.json")
HIDDEN = ("HiddenStatementV11", "p1_hidden.json")
CONTINUATION = ("ContinuationStatementV11", "p1_continuation.json")
GRADE = ("GradeStatementV11", "p1_grade.json")
DUE_GROUPS = (
    ("../v11_past/fair_due", "FairDeadlineStatementV11 FairDeadlineOrigin FairDeadlineCert FairDeadlineQuote"),
    ("../v11_past/deadline_origin", "DueOrigin"),
    ("../v11_past/deadline_graph", "DeadlineGraph"),
    ("../v11_past/deadline_ways", "DeadlineWays"),
    ("../v11_past/deadline_cut", "DeadlineCut"),
    ("../v11_past/deadline_replay", "DeadlineReplay"),
    ("../v11_past/due_seal", "FairDueSeal"),
    ("../v11_past/deadline_search", "DeadlineSearch"),
    ("../v11_past/deadline_lasso", "MissLasso"),
    ("../v11_past/due_build", "FairDueBuild"),
)


def library_sources(groups: tuple) -> dict[str, Path]:
    sources = {}
    for directory, names in groups:
        for name in names.split():
            key = ("Surface/" if directory.endswith("/Surface") else "") + name
            if key in sources:
                raise ValueError(f"duplicate library module {key}")
            sources[key] = HERE / directory / f"{name}.lean"
    return sources


# Leave all other invocations' cache inventories and keys alone.
SOURCES = library_sources(GROUPS + DUE_GROUPS if sys.argv[1:] == ["--fair-deadline"] else GROUPS)


# CPU seconds that one Lean process may use.
LIBRARY_SECONDS, JOB_SECONDS = 45, 120
# The same for a proposal about a model without states, which evaluates the assumptions in the interpreter.
STATELESS_SECONDS = 1800
# A model past the cap gets one attempt at a proof by induction. It has these CPU seconds in all, and at most so many
# for each program that writes a certificate. A model without a proof usually ends there.
ATTEMPT_SECONDS, WRITER_SECONDS = 1800, 600
def overspent(seconds: int) -> str:
    return f"the attempt reached its limit of {seconds} CPU seconds"


OVERSPENT = overspent(ATTEMPT_SECONDS)
# A proof of a proposal has these CPU seconds for its writer and the kernel.
PROOF_SECONDS = 600
PROPOSAL_OVERSPENT = overspent(PROOF_SECONDS)
# The proposer counts its own CPU seconds. These only stop one that does not, and one that hangs.
DISCOVERY_SECONDS, DISCOVERY_TIMEOUT = 150, 1800
# Its settings, which are the same for every model. Nothing here may depend on which model it is. Without a bound the
# writer has no pattern for a sequence at all, so there is one: up to 8 elements, and integers up to 8 in them. `pin` and `marks` allow cases on up to 8 integers and counts over up to 64 facts. `piece`
# only divides the kernel's work. The writer has a default for everything else.
SETTINGS = ("seq=8", "ints=8", "pin=8", "marks=64", "piece=600")
# Megabytes that a process of a job may use. Each is watched and stopped, and Lean also stops itself.
JOB_MEMORY = WRITER_MEMORY = 8192
# What tells how much a writer holds.
PS = "ps"
# At most this many Lean processes at once, for the library and for parts of a search tree.
WORKERS = min(4, os.cpu_count() or 1)
# Slices and spans stay below 1 GB each, so more of them fit. This leaves some cores alone.
SMALL = max(1, min(12, (os.cpu_count() or 1) * 3 // 4))
# A piece of a symbolic proof can need 2 GB.
HEAVY = max(1, SMALL // 2)
# This file is there while a checkout is set up (`setup`), if the binary asks for it.
MARKER: Path | None = None
# Rough kernel seconds per millisecond of search, and the seconds one part
# should take. They only divide the kernel's work, into at most 2 ** DEPTH parts.
KERNEL_RATE = 0.03
PART_SECONDS = 2.5
SPAN_SECONDS = 1.0
# Microseconds of the interpreter for one file of leaves of an assumption. The kernel takes 5 to 200 times as long.
LEAF_MICROS = 200_000
DEPTH = 6
HEAD = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
set_option pp.maxSteps 300
namespace Job
open F0.V11 SourceStatementV11
"""

# How a job ends whose proposal is no closure or no trace.
UNPROVED = re.compile(r"(Subject|Bound|Part\d*[ab]*|Leaf\d*|Judge\d*|Recall\d*|Fork\d*|Chance\d*|Fair\d*|Keep|(?:Confine\d*|Continuation|Ways|Product\d+)(?:Data|At[01]+)?|(Here|Closed|Covers|Stations|Images|Dead)\d+|Verify) failed|no closure: .*", re.S)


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


def resident(pid: int) -> float:
    """The megabytes that a process holds now, or 0 if it has ended. Without an answer there is no limit, so that is no 0."""
    try:
        done = subprocess.run([PS, "-o", "rss=", "-p", str(pid)], capture_output=True, text=True)
    except OSError as error:
        raise Refusal(f"no limit of memory: {PS} does not run") from error
    said = done.stdout.strip()
    # For a process that has ended `ps` prints nothing at all.
    if not said.isdigit() and (said or done.stderr.strip() or done.returncode not in (0, 1)):
        raise Refusal(f"no limit of memory: {PS} does not say what a process holds")
    return int(said) / 1024 if said else 0


def limited(cmd: list, seconds: int, timeout: float, log: Path, cwd: Path,
            env: dict[str, str], memory: int | None = None) -> tuple[int, dict[str, float]]:
    """Run a process within CPU seconds, and elapsed ones that only stop it if it hangs. Its exit code and its cost.
    A process is stopped once it holds more than `memory`, if there is one."""
    if memory is not None and not resident(os.getpid()):
        raise Refusal(f"no limit of memory: {PS} does not say what a process holds")
    begin, late, done, large = monotonic(), threading.Event(), threading.Event(), threading.Event()
    blind: list[Refusal] = []
    with log.open("wb") as out:
        # At the hard limit Linux kills a process without the signal that says why, so that one is a little higher.
        process = subprocess.Popen(["/bin/sh", "-c", 'ulimit -S -t "$0" && ulimit -H -t "$(($0 + 5))" && exec "$@"',
                                    str(seconds), *cmd], cwd=cwd, env=env, stdout=out, stderr=subprocess.STDOUT)

        def stop() -> None:
            late.set()
            process.kill()

        def watch() -> None:
            while not done.wait(0.5):
                try:
                    if resident(process.pid) <= memory:
                        continue
                    large.set()
                except Refusal as error:
                    blind.append(error)
                process.kill()
                return

        timer = threading.Timer(timeout, stop)
        timer.start()
        if memory is not None:
            threading.Thread(target=watch, daemon=True).start()
        try:
            _, status, used = os.wait4(process.pid, 0)
        except BaseException:
            process.kill()
            raise
        finally:
            timer.cancel()
            done.set()
        code = process.returncode = os.waitstatus_to_exitcode(status)
    cost = dict(cpu_s=used.ru_utime + used.ru_stime, wall_s=monotonic() - begin,
                peak_mb=used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10))
    if blind:
        failure = blind[0]
    elif large.is_set() and code == -signal.SIGKILL:
        failure = MemoryError()
    elif late.is_set() and code == -signal.SIGKILL:
        failure = subprocess.TimeoutExpired(cmd, timeout)
    elif code == -signal.SIGXCPU:
        failure = subprocess.TimeoutExpired(cmd, seconds)
    else:
        return code, cost
    # Only failures after wait4 have a measured cost. Keep it with the process that incurred it.
    failure.process_cost = cost
    raise failure


def spend(job: Path, name: str, cost: dict[str, float]) -> None:
    """Note what a process of a job used. Nothing that is concluded depends on it."""
    with (job / "costs.jsonl").open("a") as log:
        log.write(json.dumps(dict(process=name, **cost)) + "\n")


def compile_module(lean: Path, lib: Path, job: Path, name: str, budget: int | None = None, *,
                   charge: Callable[[float], None] | None = None) -> float:
    """Compile one module within the limits of a process. Returns its CPU seconds."""
    def record(cost: dict[str, float]) -> None:
        if charge is not None:
            charge(cost["cpu_s"])
        if job != lib:
            spend(job, name, cost)

    env = {"LEAN_PATH": str(lib) if job == lib else os.pathsep.join(map(str, (lib, job)))}
    # The library is checked in, so its needs are known. A model's are not.
    memory = 4096 if job == lib else JOB_MEMORY
    cmd = [lean, "-j1", "-s65536", f"-M{memory}", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    # The budget is CPU time, so that a busy host changes no result. Elapsed time only stops a
    # process that hangs.
    seconds = LIBRARY_SECONDS if job == lib else budget or JOB_SECONDS
    timeout = 20 * seconds
    if job != lib:
        # The optional override can only reduce the time that a phase may take.
        timeout = min(timeout, max(1, int(os.getenv("SPOCK_SOURCE_TIMEOUT_MS", str(1000 * timeout)))) / 1000)
    try:
        # Lean only looks at its limit between steps of its own. A compiled function that lists a set goes past it.
        code, cost = limited(cmd, seconds, timeout, job / (name + ".log"), job, env, None if job == lib else memory)
    except (MemoryError, subprocess.TimeoutExpired, Refusal) as error:
        if hasattr(error, "process_cost"):
            record(error.process_cost)
        if isinstance(error, MemoryError):
            refusal = Refusal("resource limit")
            refusal.module = name
            raise refusal from error
        error.module = name
        raise
    record(cost)
    if code:
        with (job / (name + ".log")).open("rb") as log:
            detail = log.read(8192)
        if any(s in detail for s in (b"heartbeats", b"out of memory", b"excessive memory consumption",
                                     b"recursion depth", b"stack overflow")):
            refusal = Refusal("resource limit")
            refusal.module = name
            raise refusal
        raise Refusal(f"{name} failed")
    return cost["cpu_s"]


def digest(file: Path) -> str:
    try:
        return sha256_file(file)
    except CacheError as error:
        raise Refusal("stale cache") from error


def source_digests() -> dict[str, str]:
    return {name: digest(path) for name, path in SOURCES.items()}


def inventory(lib: Path, lean: Path) -> dict:
    if lib.is_symlink() or any(p.is_symlink() for p in lib.rglob("*")):
        raise Refusal("stale cache")
    files = {str(p.relative_to(lib)): digest(p) for p in lib.rglob("*") if p.is_file()}
    sources = source_digests()
    if set(files) != {name + ext for name in sources for ext in (".lean", ".olean")} or any(
            files[name + ".lean"] != value for name, value in sources.items()):
        raise Refusal("stale cache")
    return {"compiler": str(lean), "binary": digest(lean), "files": files,
            "sources": sources}


def imported(lib: Path, name: str) -> set[str]:
    """The modules of the library that this one imports."""
    text = (lib / (name + ".lean")).read_text()
    return {m.replace(".", "/") for m in re.findall(r"^import (\S+)", text, re.M)} & SOURCES.keys()


def build(lean: Path, lib: Path) -> None:
    for name, src in SOURCES.items():
        shutil.copyfile(src, lib / (name + ".lean"))
    def one(name: str) -> None:
        compile_module(lean, lib, lib, name)
        (lib / (name + ".log")).unlink()

    # Lean itself rejects a missing import, so this scan only orders the work.
    schedule({name: imported(lib, name) for name in SOURCES}, one, WORKERS)


@contextmanager
def setup() -> Iterator[None]:
    """What a checkout needs once. The binary leaves its time out of the limit of a run while this file is there."""
    if MARKER:
        MARKER.touch()
    try:
        yield
    finally:
        if MARKER:
            MARKER.unlink(missing_ok=True)


def library(lean: Path) -> Path:
    parent = Path.home() / ".cache/spock-source"
    parent.mkdir(parents=True, mode=0o700, exist_ok=True)
    # A checkout update gets its own library. Existing checks may still be
    # importing the previous version, so never replace it in place.
    sources = source_digests()
    key = json.dumps([str(HERE), sources], sort_keys=True).encode()
    cache = parent / sha256(key).hexdigest()
    if not cache.exists():
        with setup(), tempfile.TemporaryDirectory(dir=parent) as tmp:
            stage = Path(tmp) / "build"
            lib = stage / "lib"
            (lib / "Surface").mkdir(parents=True)
            build(lean, lib)
            seal = inventory(lib, lean)
            if seal["sources"] != sources:
                raise Refusal("source changed during build")
            (stage / "seal.json").write_text(json.dumps(seal))
            try:
                stage.rename(cache)
            except OSError as error:
                # Another first check can publish while we build. Discard our
                # stage and validate the winning directory exactly as on a cache hit.
                if error.errno not in (errno.EEXIST, errno.ENOTEMPTY):
                    raise
    lib = cache / "lib"
    if (cache.is_symlink() or not (cache / "seal.json").is_file()
            or json.loads((cache / "seal.json").read_text()) != inventory(lib, lean)):
        raise Refusal("stale cache")
    return lib


# The programs that propose symbolic certificates, by the module that each has its `main` from.
# The ordinary proposer uses these four. History induction has its own writer.
DISCOVERY = {"symhint": ("SymHint", "F0.V11.Sym.Make.main"), "rankhint": ("RankHint", "F0.V11.Sym.Make.rankMain"),
             "probe": ("Probe", "F0.V11.Sym.Make.Probe.main"), "request": ("KeyRequest", "F0.V11.Sym.Make.KeyRequest.main")}
WRITERS = DISCOVERY | {"pasthint": ("V11PastPropose", "F0.V11.PastInduct.Propose.run")}
WRITERS["proposerankedmap"] = ("ProposeRankedMap", "F0.V11.Sym.Make.proposeRankedMap")
WRITERS["progresshint"] = ("ProgressHint", "F0.V11.Sym.Make.progressMain")


def writer(lean: Path, lib: Path, named: str = "symhint", along: Collection[str] = ()) -> Path:
    """A program that proposes symbolic certificates, compiled from the sealed library when a job first needs it.
    It is in the cache of the library, so both go together. The seal detects a stale program, not a wrong one: the
    kernel checks whatever it writes. A caller that also needs the programs `along` gets those that are missing in one go:
    they have most modules in common, and each is compiled once. One of them that fails stops nothing here. Its own call
    says why."""
    cache = lib.parent
    places = {each: cache / ("writer" if each == "symhint" else each) for each in WRITERS if each == named or each in along}
    place = places[named]
    if not place.exists():
        with ExitStack() as files:
            # Everyone takes them in the order of WRITERS, so nobody waits for a process that waits for them.
            locks = {each: files.enter_context((cache / (at.name + ".lock")).open("w")) for each, at in places.items()}
            for lock in locks.values():
                fcntl.flock(lock, fcntl.LOCK_EX)
            missing = sorted((each for each, at in places.items() if not at.exists()), key=lambda each: each != named)
            if named in missing:
                native = runpy.run_path(str(HERE.parent / "v11_sym/native.py"))
                # New for each build, so an object in it is of this library and compiler.
                with setup(), tempfile.TemporaryDirectory(dir=cache) as tmp:
                    for each in missing:
                        try:
                            link_writer(lean, lib, each, native["link"], Path(tmp)).rename(places[each])
                        except (subprocess.CalledProcessError, OSError) as error:
                            # Half a file may be left among the objects, so no other program is made from them.
                            if each != named:
                                break
                            if isinstance(error, OSError):
                                raise
                            raise Refusal(f"no certificate writer: {named}") from error
                        fcntl.flock(locks[each], fcntl.LOCK_UN)
    if place.is_symlink() or json.loads((place / "seal.json").read_text()) != sealed(cache, place, named):
        raise Refusal("stale cache")
    return place / named


def link_writer(lean: Path, lib: Path, named: str, link: Callable[..., Path], tmp: Path) -> Path:
    """The folder of one program with its seal, to be renamed to its place. The objects stay in `tmp` for the next one."""
    root, main = WRITERS[named]
    modules, todo = set(), [root]
    while todo:
        if (name := todo.pop()) not in modules:
            modules.add(name)
            todo.extend(imported(lib, name))
    stage = tmp / named
    stage.mkdir()
    program = link(lib, lib, sorted(m.replace("/", ".") for m in modules), tmp / "objects", lean, WORKERS, (root, main))
    program.rename(stage / named)
    (stage / "seal.json").write_text(json.dumps(sealed(lib.parent, stage, named)))
    return stage


def sealed(cache: Path, place: Path, named: str) -> dict[str, str]:
    return {"library": digest(cache / "seal.json"), "program": digest(place / named)}


def digest_of(request: dict) -> str:
    """The digest of a request that did not come as bytes."""
    return sha256(json.dumps(request).encode()).hexdigest()


def stage(job: Path, request: dict, digest: str | None = None, plain: bool = False) -> dict[str, bytes]:
    inputs = {
        # What a claim about a property says that it answers.
        "request": (digest or digest_of(request)).encode(),
        "graph.json": json.dumps(request["graph"], ensure_ascii=False).encode(),
        "model": request["model"].encode(),
        "limit": str(request["limit"]).encode(),
        "consent": b"yes" if request["consent"] else b"no",
        # Retry safety without symmetry or standalone fairness after an unsuccessful proof.
        "plain": b"yes" if plain else b"no",
        "hint.json": json.dumps(request.get("hint")).encode(),
        "engine.json": json.dumps(request.get("engine")).encode(),
        "Propose.lean": (HERE / "Propose.lean").read_bytes(),
        "Audit.lean": (HERE / "Audit.lean").read_bytes(),
    }
    if "projected_rank" in request:
        selection = request["projected_rank"]
        inputs["projected-index.json"] = json.dumps(selection["index"]).encode()
        inputs["projected-selection.json"] = json.dumps(selection).encode()
        inputs["Projected.lean"] = (b"import Verify\nimport Report\nset_option maxRecDepth 65536\n"
                                    b"set_option maxHeartbeats 24000000\nprojectRank% Job.verified\n")
        inputs["Audit.lean"] = b"import Projected\n" + inputs["Audit.lean"] + b"\nconfirmRank% Job.projectedRank\n"
    # Preserve the original bytes. The proposer may also produce an expanded graph, whose
    # exact equality with the source-derived graph is a separate kernel obligation.
    if b'"inductive"' in inputs["graph.json"]:
        inputs["original.json"] = inputs["graph.json"]
    for name, data in inputs.items():
        (job / name).write_bytes(data)
    return inputs


def declarations(graph: dict, model: str) -> dict[str, list]:
    """Effective state predicates in the entry file, with the nearest override of each setting."""
    if not graph["files"]:
        return {}
    entry = graph["files"][0]
    models = {item["Model"]["name"]["text"]: item["Model"] for item in entry["ast"]["items"] if "Model" in item}
    stated: dict[str, list] = {}
    at = models.pop(model, None)
    while at is not None:
        for key, value in ((x["Set"]["key"]["text"], x["Set"]["value"]) for x in at["entries"] if "Set" in x):
            if key in ("constraints", "invariants", "inductive") and key not in stated:
                kind = value["kind"]
                # Even an unreadable override hides the inherited setting.
                if "Seq" in kind:
                    stated[key] = kind["Seq"]
                else:
                    stated[key] = [value] if "Path" in kind else []
        if at["base"] is None:
            break
        at = models.pop(at["base"]["text"], None)
        if at is None:
            return {}  # An external base or a cycle. Leave resolution to the reader.
    return stated


def asserted(graph: dict, model: str) -> tuple[dict, str]:
    """Where the writers take their candidates for an invariant: the source with one more model, whose invariants are
    what the author states of the states of this one. Those are its `constraints`, `invariants` and `inductive`. There is
    no other place to take one from. Nothing trusts the choice, because the claim is about `graph` alone."""
    stated = declarations(graph, model)
    if not (stated.get("constraints") or stated.get("inductive")):
        return graph, model
    every = [x for key in ("constraints", "invariants", "inductive") for x in stated.get(key, [])]
    entry, *others = graph["files"]
    selected = next(x["Model"] for x in entry["ast"]["items"] if "Model" in x and x["Model"]["name"]["text"] == model)
    name, span = "asserted", selected["span"]
    while name in graph["models"]:
        name += "_"
    word = lambda text: dict(text=text, span=span)  # noqa: E731
    setting = dict(key=word("invariants"), span=span, value=dict(kind=dict(Seq=every), span=span))
    added = dict(name=word(name), base=word(model), span=span, entries=[dict(Set=setting)])
    ast = dict(entry["ast"], items=[*entry["ast"]["items"], dict(Model=added)])
    return dict(graph, files=[dict(entry, ast=ast), *others], models=[*graph["models"], name]), name


class Fixture(NamedTuple):
    """What the controls of the proof engine give the writers instead: a hint of `v11_sym`, and more settings. No request
    has one, so nothing that the binary sends can."""
    graph: dict
    model: str
    settings: tuple[str, ...] = ()
    # What comes before them. A proposal brings all of its own.
    base: tuple[str, ...] = SETTINGS
    key_replay: int | Literal["cycle"] | None = None


class Proposed(NamedTuple):
    """A proposal of `induction.py`: what the writers get, and what its claim is about."""
    fixture: Fixture
    covers: dict
    cost: dict[str, float]
    begun: float
    # The induction job receives only the proposed coverage in place of the engine
    # response. Retain its size signal for the attempt log alone.
    large: bool = False


def lost_predicate(job: Path, reason: str, original: dict, model: str, hint: Fixture) -> str:
    """Explain a failed writer's split predicate only when it maps back to a source expression.
    SymHint.report indexes the writer's invariants, which can include constraints or generated clauses.
    """
    prefix = "no symbolic certificate: "
    if not reason.startswith(prefix + "predicate "):
        return reason
    report = job / "symhint/sym.json.failure"
    try:
        if report.is_symlink() or not report.is_file() or report.stat().st_size > 1 << 20:
            return reason
        branch = json.loads(report.read_bytes())
        obligation, _, context = reason.removeprefix(prefix).partition("\n")
        if branch["refutes_model"] is not False or branch["obligation"] != obligation:
            return reason
        if branch["phase"] not in ("start", "step"):
            return reason
        lost = branch["lost"]
        index, clause = lost["invariant"], lost["clause"]
        if any(type(n) is not int or n < 0 for n in (index, clause)):
            return reason
        expr = declarations(hint.graph, hint.model)["invariants"][index]
        for key, entries in declarations(original, model).items():
            for i, source in enumerate(entries):
                if source != expr:
                    continue
                path = "::".join(x["text"] for x in source["kind"]["Path"]["segments"])
                span = source["span"]
                where = f"{original['files'][0]['path']} bytes {span['lo']}..{span['hi']}"
                return (f"{prefix}{obligation.partition(':')[0]} in the {branch['phase']} obligation, "
                        f"{key}[{i}] {path} at {where}, clause {clause}" + ("\n" + context if context else ""))
    except (OSError, ValueError, KeyError, IndexError, TypeError, RecursionError):
        pass  # An incomplete diagnosis cannot replace the original refusal.
    return reason


def certificate(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes], fixture: Fixture | None = None) -> None:
    """Run the writer on copies of the inputs in a directory of its own, and take one file from there. For a ranking
    another writer makes a second certificate from that one."""
    graph, model = json.loads(inputs["graph.json"]), inputs["model"].decode()
    plan = json.loads((job / "plan.json").read_bytes())
    if fixture is not None and fixture.key_replay is not None:
        if (not proposing(inputs) or inputs["hint.json"] != b"null" or plan["constrained"]
                or plan["steps"] != (fixture.key_replay == "cycle")
                or plan["maps"] or plan["past"] or plan["ranking"] or plan["composed"]):
            raise Refusal("key proof for wrong statement")
        evidence = dict(request=inputs["request"].decode(), proof=fixture.key_replay)
        inputs["key.json"] = json.dumps(evidence, sort_keys=True, separators=(",", ":")).encode()
        (job / "key.json").write_bytes(inputs["key.json"])
        return
    if plan["past"]:
        written(lean, lib, job, "pasthint", ["graph.json", model, "sym.json", *SETTINGS],
                {"graph.json": inputs["graph.json"]}, "sym.json")
        return
    original = json.loads(inputs["original.json"]) if "original.json" in inputs else graph
    hint = fixture or Fixture(*asserted(original, model))
    declared = fixture is None and json.loads((job / "packet.json").read_bytes()).get("inductive_") is not None
    if declared:
        # Only split the candidates. Every assertion on the original graph remains a goal.
        split = runpy.run_path(str(HERE.parent / "v11_ranked_map/declared.py"))["split"]
        hint = Fixture(*split(original, model, hint.graph, hint.model))
    settings = [*hint.base, *hint.settings]
    settings += [f"{name}={plan[of]}" for name, of in (("edges", "edges"), ("maps", "requests")) if plan[of] is not None]
    copies = {"graph.json": inputs["graph.json"], "hint_graph.json": json.dumps(hint.graph, ensure_ascii=False).encode()}
    source = ["graph.json", model, "hint_graph.json", hint.model]
    if declared:
        source.insert(0, "declared")
    try:
        written(lean, lib, job, "symhint", [*source, "sym.json", *settings], copies, "sym.json")
    except Refusal as error:
        if fixture is not None:
            raise
        raise Refusal(lost_predicate(job, str(error), original, model, hint)) from error
    if plan["rank"] is not None:
        copies["sym.json"] = (job / "sym.json").read_bytes()
        written(lean, lib, job, "rankhint", [*source, "sym.json", str(plan["rank"]), "rank.json", *settings], copies,
                "rank.json")


def last_obligation(log: Path) -> str:
    """A killed writer can leave a partial line, or no log at all."""
    try:
        with log.open("rb") as stream:
            stream.seek(max(0, os.fstat(stream.fileno()).st_size - 8192))
            tail = stream.read(8192)
    except OSError:
        return ""
    for line in reversed(tail.split(b"\n")[:-1]):
        label, _, site = line.partition(b"\t")
        if label == b"obligation" and site.strip():
            return ", last reported obligation: " + site.decode(errors="replace")[:400]
    return ""


def written(lean: Path, lib: Path, job: Path, named: str, args: list[str], copies: dict[str, bytes], out: str) -> None:
    """Run one writer. Only a certificate goes to the kernel. A failure report can inform the message."""
    program, place = writer(lean, lib, named), job / named
    place.mkdir()
    for name, data in copies.items():
        (place / name).write_bytes(data)
    log = job / (named + ".log")
    try:
        code, cost = limited([program, *args], WRITER_SECONDS, 20 * WRITER_SECONDS, log, place,
                             dict(os.environ), WRITER_MEMORY)
    except subprocess.TimeoutExpired as error:
        raise Refusal(f"no symbolic certificate: the writer reached its limit of {WRITER_SECONDS} CPU seconds{last_obligation(log)}") from error
    except MemoryError as error:
        raise Refusal(f"no symbolic certificate: the writer reached its limit of {WRITER_MEMORY} MB{last_obligation(log)}") from error
    spend(job, named, cost)
    if code:
        said = log.read_text(errors="replace").strip()
        raise Refusal(f"no symbolic certificate: {said.rpartition('uncaught exception: ')[2][:8192]}")
    found = place / out
    if found.is_symlink() or not found.is_file():
        raise Refusal("no symbolic certificate: the writer left none")
    shutil.copyfile(found, job / out)


def propose(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes], budget: int | None = None,
            fixture: Fixture | None = None) -> None:
    """Choose a path, and for a symbolic one get the certificate. Nothing here is trusted."""
    compile_module(lean, lib, job, "Propose", budget)
    if "original.json" in inputs and json.loads((job / "packet.json").read_bytes()).get("inductive_") is not None:
        inputs["graph.json"] = (job / "graph.json").read_bytes()
    if json.loads((job / "plan.json").read_bytes())["route"] == "symbolic":
        certificate(lean, lib, job, inputs, fixture)


def turns(depth: int) -> list[str]:
    """Every path of `depth` turns from the root of a tree, `0` for left."""
    return [format(i, f"0{depth}b") if depth else "" for i in range(2 ** depth)]


FAST = "theorem bound : Bound subject model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
BOUND = {False: "theorem bound : Bound subject model scope context.base := ⟨kernel_rfl%, kernel_rfl%⟩\n",
         True: "theorem bound : BoundC subject model scope context := ⟨kernel_rfl%, kernel_rfl%⟩\n"}
CLAIM = """theorem verified : Claim subject model scope% slots% (pendingOf subject model) ({outcome}) :=
  claim (coverage := scope) kernel_rfl% ({proof})
"""
# The same for a claim that covers step properties. `bound` is about the model and its properties at
# once, and `boundC_of_boundS bound` about the states alone.
STEPPED = "def stepped : StepContext := steppedOf% context\n"
STEP_BOUND = "theorem bound : BoundS subject model scope stepped := ⟨kernel_rfl%, kernel_rfl%⟩\n"
STEP_CLAIM = """theorem verified : StepStatementV11.Claim subject model scope% slots% listing%
    (pendingOf subject model) ({outcome}) :=
  StepStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""
# The same for a claim with the requests of `refines`. It is about the steps as well, whether or not the model has
# step properties, so `plan["steps"]` holds too. `bound` is about everything and `step_bound` about the steps.
MAPPED = "def mapped : RefineContext := mappedOf% stepped\n"
MAP_STEPS = "theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound\n"
MAP_BOUND = "theorem bound : BoundR subject model .finite scope mapped := ⟨kernel_rfl%, kernel_rfl%⟩\n" + MAP_STEPS
# Both checks ask the reader to place the requests. On a slot closure the
# outcome is already known, so the kernel can share the reduction of placed.
MAP_SLOT_BOUND = """theorem mapSource : BoundR subject model .finite scope mapped ∧
    RefineStatementV11.describes subject model .finite scope% slots% listing% standings% scope .safe = true :=
  ⟨⟨kernel_rfl%, kernel_rfl%⟩, kernel_rfl%⟩
theorem bound : BoundR subject model .finite scope mapped := mapSource.1
""" + MAP_STEPS
MAP_CLAIM = """theorem verified : RefineStatementV11.Claim subject model .finite scope% slots% listing% standings%
    (RefineStatementV11.pendingOf subject model .finite ({outcome})) ({outcome}) :=
  RefineStatementV11.claim (coverage := scope) {description} ({proof})
"""
OPENS = "theorem opens : opensAll mapped = true := kernel_rfl%\n"
# The same for a claim that decides a property. It is about the steps and the requests as well, of which there may be
# none, so `plan["steps"]` and `plan["maps"]` hold too. `judged_bound` is about everything.
JUDGING = "def judging : TemporalContext := judgingOf% mapped\n"
JUDGED_BOUND = """theorem judged_bound : BoundT subject model scope judging := ⟨kernel_rfl%, kernel_rfl%⟩
theorem bound : BoundR subject model .finite scope mapped := boundR_of_boundT judged_bound
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
JUDGED_CLAIM = """theorem verified : TemporalStatementV11.Claim subject model scope% slots% listing% standings%
    (TemporalStatementV11.pendingOf subject model ({outcome})) answers% ({outcome}) :=
  TemporalStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""
# What shows that a property holds, state by state: a way to a fair loop, which is the same for every property, and that no
# fair run of the product of this one breaks it.
WAYS = """waytable "temporal.json" {key}
statecheck goes := {predicate}
"""
PAIRED_SLOTS = """noncomputable def checks : List (V → Bool) := [goes, passes0]
statecheck paired := fun v => checks.all (· v)
"""
PAIRED_PROOFS = """theorem w_ : EachState goes t_ := EachState.atIndex checks 0 kernel_rfl% both_
theorem j0_ : EachState passes0 t_ := EachState.atIndex checks 1 kernel_rfl% both_
"""
# The starts can fill the closure. Check them in eighths so each declaration
# releases its product lookups before the next one starts.
PRODUCT = """nodetable {i} "temporal.json" {key}
def asked{i} : JudgedT := askedOf% {i}
statecheck passes{i} := {predicate}
theorem placed{i} : judging.at_ (holdingAt% {i}) = some asked{i} := kernel_rfl%
theorem begins{i} : judging.startsFor asked{i} nodes{i}_ suffix{i}_ = true := by
  first
  | rewrite [show suffix{i}_ = true from rfl]
    exact kernel_rfl%
  | change (judging.product asked{i}).begins nodes{i}_ asked{i}.form.plain = true
    rewrite [Product.begins]
    iterate 3 (all_goals apply Fast.starts_halves)
    all_goals as_aux_lemma => exact kernel_rfl%
"""
JUDGED_AT = "theorem judged{i} : ∃ j ∈ judging.judged, j.at_ = holdingAt% {i} ∧ judging.Holds j :=\n"
JUDGED = JUDGED_AT + "  judged_each suffix{i}_ placed{i} {reached} w_ j{i}_ begins{i}\n"
JUDGED_SLOT = JUDGED_AT + "  Fast.judged suffix{i}_ placed{i} {reached} {body} w_ j{i}_ begins{i}\n"
# The same for a claim that decides a property of the past or a deadline. It has the older properties too, so `judging`
# is part of the finite proof. Induction uses the same claim with no older properties.
RECALLING = "def recalling : PastContext := recallingOf% judging\n"
PAST_BOUND = """theorem past_bound : BoundP subject model scope recalling := ⟨kernel_rfl%, kernel_rfl%⟩
theorem judged_bound : BoundT subject model scope judging := boundT_of_boundP past_bound
theorem bound : BoundR subject model .finite scope mapped := boundR_of_boundT judged_bound
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
PAST_CLAIM = """theorem verified : PastStatementV11.Claim subject model scope% slots% listing% standings%
    (PastStatementV11.pendingOf subject model ({outcome})) answers% timed% ({outcome}) :=
  PastStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""
# The same for a claim that decides a property of branching time, with the older ones and those of the past. One that fails
# does so in a safe model, so either claim is about a closure.
FORKING = "def forking : BranchContext := branchingOf% recalling\n"
BRANCH_BOUND = """theorem branch_bound : BoundW subject model scope forking := ⟨kernel_rfl%, kernel_rfl%⟩
theorem past_bound : BoundP subject model scope recalling := boundP_of_boundW branch_bound
""" + PAST_BOUND.partition("\n")[2]
BRANCH_CLAIM = """theorem verified : BranchStatementV11.Claim subject model scope% slots% listing% standings%
    (BranchStatementV11.pendingOf subject model ({outcome})) answers% timed% forked% ({outcome}) :=
  BranchStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""

# The same for a claim that decides a property about chances. No other property of such a model is judged, so the contexts below
# are only what the reader of these goes through. One that fails does so in a safe model too.
CHANCING = "def chancing : ProbContext := chancesOf% forking\n"
PROB_BOUND = """theorem prob_bound : BoundD subject model scope chancing := ⟨kernel_rfl%, kernel_rfl%⟩
theorem branch_bound : BoundW subject model scope forking := boundW_of_boundD prob_bound
""" + BRANCH_BOUND.partition("\n")[2]
PROB_CLAIM = """theorem verified : ProbStatementV11.Claim subject model scope% slots% listing% standings%
    (ProbStatementV11.pendingOf subject model ({outcome})) answers% timed% forked% chancePlaces% ({outcome}) :=
  ProbStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""

# The same for a claim that decides a property of a model with constraints. The older reader judges none of those, so
# `confining` is about `mapped` and has the fairness itself. What holds is proved over the list of all admitted states.
CONFINING = "def confining : ConfinedContext := confiningOf% mapped\n"
CONFINED_BOUND = """theorem confined_bound : BoundQ subject model scope confining := ⟨kernel_rfl%, kernel_rfl%⟩
theorem bound : BoundR subject model .finite scope mapped := boundR_of_boundQ confined_bound
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
CONFINED_CLAIM = """theorem verified : ConfinedStatementV11.Claim subject model scope% slots% listing% standings%
    (ConfinedStatementV11.pendingOf subject model ({outcome})) answers% bounds% ({outcome}) :=
  ConfinedStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""


# The same for a claim about the requests whose specs state a fairness. `fair_bound` is about everything but the
# properties. If any of them holds, `entire` has every request that is judged, for its starts and its steps.
FAIRLY = "def fairly : FairContext := fairOf% mapped\n"
ENTIRE = "def entire : RefineContext := fairly.whole\n"
FAIR_ALONE = "theorem fair_bound : BoundF subject model scope fairly := ⟨kernel_rfl%, kernel_rfl%⟩\n"
FAIR_BOUND = FAIR_ALONE + """theorem bound : BoundR subject model .finite scope mapped := boundR_of_boundF fair_bound
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
FAIR_CLAIM = """theorem verified : FairRefineStatementV11.Claim subject model scope% slots% listing% standings% fairs%
    (FairRefineStatementV11.pendingOf subject model ({outcome})) answers% ({outcome}) :=
  FairRefineStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""
# One request that holds, and the checks that its proof passes. Of a model with many states each takes up to a minute.
# Proof data is reduced by the kernel. Compiling it to executable code can
# exhaust the compiler's recursion depth on large concrete transition lists.
KEPT = """def entry{i} : FairRefined := keptOf% {i}
noncomputable def kept{i} : FairProof := fairProof% "fair.json" {key}
"""
KEEPS = dict(Here="fairly.at_ (keptAt% {i}) = some entry{i}", Closed="closes fairly.temporal t kept{i}.ways = true",
             Covers="kept{i}.covers t = true", Stations="kept{i}.stations.toList.all (stationOk fairly entry{i}) = true",
             Images="kept{i}.images.toList.all (imageOk entry{i}) = true",
             Dead="kept{i}.dead fairly 0 entry{i}.goals.fairness.clauses kept{i}.graphs = true")


# The same by the one reading of the fairness, for a claim that decides a property or such a request by that.
BEHAVING = """def behaving : BehaviorContext := behavingOf% mapped
def judging : TemporalContext := behaving.temporal
def fairly : FairContext := behaving.fair
"""
BEHAVIOR_BOUND = """theorem behavior_bound : BoundB subject model scope behaving := ⟨kernel_rfl%, kernel_rfl%⟩
theorem bound : BoundR subject model .finite scope mapped := boundR_of_boundB behavior_bound
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
BEHAVIOR_CLAIM = """theorem verified : BehaviorStatementV11.Claim subject model scope% slots% listing% standings% lists%
    (BehaviorStatementV11.pendingOf subject model ({outcome})) ({outcome}) :=
  BehaviorStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""


# A model that binds effects or needs copies of generic functions is proved on its normal form, with its steps and its
# requests. Then the claim about that one becomes one about the source, with every place there.
SUBJECT = 'def subject : Surface.Graph := inputGraph% "graph.json"\n'
COMPOSED = """def origin : Surface.Graph := inputGraph% "graph.json"
def normal : Compose.Normal := normalOf%
def subject : Surface.Graph := normal.graph
"""
LIFT = """theorem in_place : Compose.BoundQ origin model .finite sourceCoverage% normal mapped :=
  ⟨kernel_rfl%, bound.1, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem verified : ComposeStatementV11.Claim origin model .finite idle% bindings% sourceScope% sourceSlots%
    sourceListing% sourceStandings% (ComposeStatementV11.pendingOf normal model .finite ({outcome})) ({placed}) :=
  ComposeStatementV11.claim (scope := scope%) (ks := slots%) (ps := listing%) (rs := standings%) in_place inner
    kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%
"""
# The same for a source that is made one file before that. `origins%` has the source of each place in the claim.
IMPORTED = """def source : Surface.Graph := inputGraph% "graph.json"
def flat : Import.Flat := flatOf%
def origin : Surface.Graph := flat.graph
def normal : Compose.Normal := normalOf%
def subject : Surface.Graph := normal.graph
"""
FLATTENED = "theorem flattened : Import.flatten source model = .ok flat := kernel_rfl%\n"
IMPORT_LIFT = FLATTENED + LIFT.replace("theorem verified", "theorem placed") + """theorem verified : ComposeStatementV11.ImportClaim source model .finite items% origins% copies% idle% bindings%
    sourceScope% sourceSlots% sourceListing% sourceStandings%
    (ComposeStatementV11.pendingOf normal model .finite ({outcome})) ({placed}) :=
  ComposeStatementV11.import_flat flattened placed
"""
PLACED_LIFT = FLATTENED + """theorem in_place : Compose.BoundQ origin model .finite sourceCoverage% normal mapped :=
  ⟨kernel_rfl%, bound.1, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem verified : PlacedBehaviorStatementV11.Claim source model items% origins% copies% idle% bindings% sourceScope%
    sourceSlots% sourceListing% sourceStandings% sourceLists%
    (PlacedBehaviorStatementV11.pendingOf normal model ({outcome})) ({placed}) :=
  PlacedBehaviorStatementV11.claim (scope := scope%) (ks := slots%) (ps := listing%) (rs := standings%) (r := lists%)
    flattened in_place inner kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl% kernel_rfl%
"""
FAILED_MAP = ".refinementViolation trace "
# The outcomes that have a place, and how each reads at its place in the source.
PLACES = ((FAILED_MAP + "failure", FAILED_MAP + "sourceFailure%"),
          (".holds keptProperties% keptRequests%", ".holds sourceKeptProperties% sourceKeptRequests%"),
          (".refuted failingAt% ", ".refuted sourceFailingAt% "), (".broken clauseAt% ", ".broken sourceClauseAt% "))


def claimed(plan: dict, outcome: str, proof: str) -> str:
    claim = (BEHAVIOR_CLAIM if plan["behavior"] else FAIR_CLAIM if plan["fair"] else JUDGED_CLAIM if plan["temporal"] else
             PAST_CLAIM if plan["past"] else BRANCH_CLAIM if plan["branching"] else PROB_CLAIM if plan["chances"] else
             CONFINED_CLAIM if plan["confined"] else MAP_CLAIM if plan["maps"] else STEP_CLAIM if plan["steps"] else CLAIM)
    description = "mapSource.2" if plan.get("route") in ("slots", "slotsC") else "kernel_rfl%"
    text = claim.format(outcome=outcome, proof=proof, description=description)
    if plan["composed"]:
        placed = outcome
        for inner, at_ in PLACES:
            placed = placed.replace(inner, at_)
        if plan["behavior"] and outcome == ".violation trace failure":
            placed = ".violation trace sourceFailure%"
        lift = PLACED_LIFT if plan["behavior"] else IMPORT_LIFT if plan["imported"] else LIFT
        text = text.replace("theorem verified", "theorem inner") + lift.format(outcome=outcome, placed=placed)
    return text


def bounded(plan: dict, plain: str) -> str:
    """The theorem `bound`. `plain` is the one for a model without constraints whose steps are not judged."""
    if plan["behavior"]:
        return BEHAVIOR_BOUND
    if plan["past"]:
        return PAST_BOUND
    if plan["branching"]:
        return BRANCH_BOUND
    if plan["chances"]:
        return PROB_BOUND
    if plan["confined"]:
        return CONFINED_BOUND
    if plan["fair"]:
        return JUDGED_BOUND + FAIR_ALONE if plan["safe"] else FAIR_BOUND
    mapped = MAP_SLOT_BOUND if plan.get("route") in ("slots", "slotsC") else MAP_BOUND
    return (JUDGED_BOUND if plan["temporal"] else mapped if plan["maps"] else STEP_BOUND if plan["steps"] else
            BOUND[True] if plan["constrained"] else plain)


def step_bound(plan: dict) -> str:
    """The proof about the model and its steps, for a claim that is about both."""
    return "step_bound" if plan["maps"] else "bound"


def judgements(plan: dict, depth: int, sliced: bool, *, paired_response: bool = False) -> dict[str, str]:
    """For each property that holds, the theorems that its proof passes, and for one of branching time or about chances also if
    it fails. The table has every reachable state: `t_` with its slices, or the search tree `t` with its subtrees, down to `depth`."""
    table = "t_" if sliced else "t"
    says = ("failsW forking forkFailing% {} marks{} forkShown%" if plan["forked"] else
            "provesW forking (forkAt% {1}) {0} marks{1}")
    # With expanded fairness the property may use ordinary products or statewise suffix checks.
    older = {f"Judge{i}": f"""def proof{i} : BehaviorProof := behaviorProof% "temporal.json" {json.dumps(key)}
theorem judged{i} : provesBehavior judging (holdingAt% {i}) {table} proof{i} = true := by
  try refine BehaviorProof.whole_checked (b := proof{i}) rfl ?_ ?_ ?_
  all_goals as_aux_lemma => exact kernel_rfl%
""" for i, key in enumerate(plan["holding"]) if i not in plan.get("suffixes", [])
             } if plan["behavior"] else statewise(plan, depth, sliced)
    for i, key in enumerate(plan["within"]):
        name = f"Confine{i}"
        statement = f"theorem confined{i} : provesQ confining (boundAt% {i}) {table} within{i} = true := "
        if plan.get("responsePieces"):
            paired = paired_response and i == 0
            rows = "(c_.2 c_.1.1)" if paired else f"q{i}_"
            # Release the first half's reductions before checking the remaining duties.
            first = f"SuffixQ.portion true confining (boundAt% {i}) within{i}"
            older[name] = (("" if paired else older[name]) + f"theorem graphs{i} : {first} = true := kernel_rfl%\n"
                           + statement + f"SuffixQ.checked {rows} (SuffixQ.rest_halves graphs{i} kernel_rfl%)\n")
        else:
            older[name] = (f'def within{i} : KeptQ := within% "confined.json" {json.dumps(key)}\n'
                           + statement + "kernel_rfl%\n")
    past = {f"Recall{i}": f"""def history{i} : Kept := kept% "past.json" {json.dumps(key)}
theorem recalled{i} : provesP recalling (recalledAt% {i}) {table} history{i} = true := kernel_rfl%
""" for i, key in enumerate(plan["recalled"])}
    chance = ("failsD chancing chanceFailing% {} odds{} chanceStart%" if plan["unlikely"] else
              "provesD chancing (chanceAt% {1}) {0} odds{1}")
    past |= {f"Chance{i}": f"""def odds{i} : Odds := odds% "odds.json" {json.dumps(key)}
theorem chance{i} : {chance.format(table, i)} = true := kernel_rfl%
""" for i, key in enumerate(plan["odds"])}
    return older | past | {f"Fork{i}": f"""def marks{i} : Marks := marks% "branch.json" {json.dumps(key)}
theorem fork{i} : {says.format(table, i)} = true := kernel_rfl%
""" for i, key in enumerate(plan["forks"])}


class StateCheck(NamedTuple):
    declarations: str
    each: str
    middle: str
    predicate: str

    def leaf(self, at: str) -> str:
        return f'eachslice {self.each} {self.middle} {self.predicate} "{at}"\n'


def state_checks(plan: dict, *, paired_response: bool = False) -> dict[str, StateCheck]:
    if plan.get("responsePieces"):
        def test(i: int) -> str:
            return "rowWith" if paired_response and i == 0 else "row"

        return {f"Confine{i}": StateCheck(f"""def within{i} : KeptQ := within% "confined.json" {json.dumps(key)}
noncomputable def waiting{i} := SuffixQ.{test(i)} confining (boundAt% {i}) within{i}
""", f"q{i}", f"u{i}", f"waiting{i}") for i, key in enumerate(plan["within"])}
    if plan.get("continuation"):
        # Like fair refinement evidence, the table can exceed the code generator's
        # recursion limit. Only the kernel needs to reduce it.
        return {"Continuation": StateCheck("""def continuing : TemporalContext :=
  continuingOf% (mappedOf% (steppedOf% context))
noncomputable def paths : Map Way := continuationWays%
noncomputable def goes : V → Bool := ContinuationStatementV11.good continuing paths
""", "w", "x", "goes")}
    if (plan["behavior"] and not plan.get("layeredBehavior")) or not plan["holding"]:
        return {}
    keys = [json.dumps(key) for key in plan["holding"]]

    def predicate(name: str, args: str) -> str:
        if plan["route"] == "slots":
            # Match the projection in Fast.Joint.step so the kernel can share
            # the transition. Fast.judged still requires judging.base.
            base = "mapped.steps.context.base" if plan["maps"] and plan["depth"] and name == "passes" else "judging.base"
            test = "Fast.passesWith judging" if name == "passes" else f"judging.{name}With"
            return f"Fast.onSteps {base} ({test} {args})"
        return f"judging.{name} {args}"

    ways = WAYS.format(key=keys[0], predicate=predicate("goesOn", "ways_"))
    checks = {} if plan["route"] == "slots" else {"Ways": StateCheck(ways, "w", "x", "goes")}
    for i, key in enumerate(keys):
        test = predicate("passes", f"asked{i} nodes{i}_ empty{i}_ suffix{i}_")
        product = PRODUCT.format(i=i, key=key, predicate=test)
        if i == 0 and plan["route"] == "slots":
            # Both tests reduce the same transition. Pair the ways with just
            # one product so the reduction never retains several node tables.
            checks["Product0"] = StateCheck(product + ways + PAIRED_SLOTS, "both", "mid", "paired")
        else:
            checks[f"Product{i}"] = StateCheck(product, f"j{i}", f"k{i}", f"passes{i}")
    return checks


def statewise(plan: dict, depth: int, sliced: bool) -> dict[str, str]:
    """The checks of each state for the properties that hold, along the slices or the subtrees, joined to the whole table."""
    def along(check: StateCheck) -> str:
        """`h_` for the table and `r_` for a state between two parts of it, from `good` at every state."""
        declarations, h, r, good = check
        if sliced:
            # With several slices the declarations and leaves come from imported modules.
            parts = "" if depth else declarations + check.leaf("")
        else:
            parts = declarations + "".join(
                f"theorem {h}_{at} : EachState {good} t{at} := (kernel_rfl% : t{at}.every {good} = true)\n"
                for at in turns(depth))
        table = "t_" if sliced else "t"
        return parts + "".join(
            f"theorem {h}_{at} : EachState {good} {table}{at} := EachState.node {h}_{at}0 "
            + (f"{r}_{at}" if sliced else f"(kernel_rfl% : {good} v{at} = true)") + f" {h}_{at}1\n"
            for d in reversed(range(depth)) for at in turns(d))

    return {name: along(check) for name, check in state_checks(plan).items()}


def joined(plan: dict, reached: str) -> str:
    """That each of them holds, from those checks. `reached` says that the table has every reachable state."""
    if plan.get("continuation"):
        return ("theorem continues : ContinuationStatementV11.Checked continuing := "
                f"ContinuationStatementV11.checked (c := continuing) (ways := paths) {reached} w_\n")
    return "" if plan["behavior"] else "".join(JUDGED.format(i=i, reached=reached) for i in range(len(plan["holding"])))


def keepings(plan: dict) -> dict[str, str]:
    """For each fair request that holds, the theorems that its proof passes: a module for each if they are slow."""
    # A single reduction of all stations or paths can retain the transitions
    # of the entire state space. Split the same maps as in fair_pieces.
    proofs = {"Stations": """by
  refine FairPieces.halves (xs := FairPieces.rows kept{i}.stations) (test := stationOk fairly entry{i}) ?_ ?_
  all_goals as_aux_lemma => exact kernel_rfl%""",
              "Closed": """by
  rw [closes, Bool.and_eq_true]
  refine ⟨?_, FairPieces.halves (xs := FairPieces.rows kept{i}.ways)
    (test := fun x => leads fairly.temporal kept{i}.ways x.1 x.2) ?_ ?_⟩
  all_goals as_aux_lemma => exact kernel_rfl%"""}
    parts = {f"{name}{i}": f"theorem {name.lower()}{i} : {claim.format(i=i)} := "
             + proofs.get(name, "kernel_rfl%").format(i=i) + "\n"
             for i in range(len(plan["keeping"])) for name, claim in KEEPS.items()}
    return parts if plan["ms"] * KERNEL_RATE > PART_SECONDS else {"Keep": "".join(parts.values())}


def fair_pieces(plan: dict, depth: int) -> tuple[dict[str, str], str]:
    """Check the full lists in pieces, splitting the maps before flattening them."""
    parts: dict[str, str] = {}
    join = ""

    def split(name: str, rows: str, test: str, d: int, path: str, previous: int | None = None) -> str:
        if not d:
            part = name + "At" + path
            module = "Fair" + path
            proof = "kernel_rfl%"
            if previous is not None:
                # A step can point outside this piece. Reuse the proof only
                # when both the way map and the station map agree.
                proof = f"""by
  first
  | rw [show kept{previous + 1}.ways = kept{previous}.ways from rfl,
        show kept{previous + 1}.stations = kept{previous}.stations from rfl]
    exact Way{previous}At{path}
  | exact kernel_rfl%"""
            parts[module] = parts.get(module, "") + f"theorem {part} : {rows}.toList.all ({test}) = true := {proof}\n"
            return part
        left = split(name, f"{rows}.split.1", test, d - 1, path + "0", previous)
        right = split(name, f"{rows}.split.2", test, d - 1, path + "1", previous)
        return f"(FairPieces.halves (xs := {rows}) (test := {test}) {left} {right})"

    # Split both whole-table lookups before reducing them. Each declaration
    # releases its subtree's reductions, including those for the way index
    # that previously stayed live while Verify joined the fair request.
    piece = "?_"
    for _ in range(min(depth, 5)):
        piece = f"(EachState.node {piece} ?_ {piece})"
    for i in range(len(plan["keeping"])):
        for name in ("Here", "Images"):
            parts[f"{name}{i}"] = f"theorem {name.lower()}{i} : {KEEPS[name].format(i=i)} := kernel_rfl%\n"
        p = f"kept{i}"
        parts[f"Covers{i}"] = f"""theorem present{i} : EachState (FairPieces.indexed {p}) t := by
  refine {piece}
  all_goals try unfold EachState
  all_goals as_aux_lemma => exact kernel_rfl%
"""
        ways = split(f"Way{i}", f"(FairPieces.rows {p}.ways)", f"FairPieces.way fairly {p}.ways {p}.stations",
                     depth, "", i - 1 if i else None)
        rows = f"(FairPieces.rows {p}.stations)"
        stations = split(f"Station{i}", rows, f"stationOk fairly entry{i}", depth, "")
        edges = split(f"Edge{i}", rows, f"FairPieces.edges fairly entry{i} {p}", depth, "")
        join += f"""theorem stations{i} : {KEEPS["Stations"].format(i=i)} := {stations}
theorem closed{i} : closes fairly.temporal t {p}.ways = true := by
  rw [closes, Bool.and_eq_true]
  exact ⟨(FairPieces.indexes present{i}).1, FairPieces.ways (p := {p}) stations{i} {ways}⟩
theorem checkedFair{i} : ∃ proof, provesF fairly (keptAt% {i}) t proof = true :=
  FairPieces.proves (p := {p}) here{i} closed{i} (FairPieces.indexes present{i}).2 stations{i} images{i} kernel_rfl% {edges}
"""
    return parts, join


def with_request(plan: dict, i: int, step: str) -> str:
    if plan.get("fairPieces"):
        return f"(Exists.elim checkedFair{i} (fun _ proof => {step} proof))"
    checks = " ".join(f"{name.lower()}{i}" for name in KEEPS)
    return f"({step} (provesF_of {checks}))"


def kept(plan: dict, older: str, proof: str) -> str:
    """The claim about a closure on which fair requests hold. `older` says that its steps are safe, and `proof` the
    same of the plain requests. Every request is safe before any of them holds."""
    text = f"""theorem safety : SafeF subject model scope [] ∧ ∀ f ∈ fairly.judged, f.refined.Holds fairly.base.steps :=
  safety_all fair_bound ({older}) (inside starts c) opens m
"""
    held, whole = "safety.1", f"((safeT_nil judged_bound).mpr ({proof}))"
    for i in reversed(range(len(plan["keeping"]))):
        held = with_request(plan, i, f"holdsF fair_bound {held} safety.2 starts c")
    for i in reversed(range(len(plan["holding"]))):
        whole = f"(holdsT_each judged_bound {whole} judged{i})"
    return text + claimed(plan, ".holds keptProperties% keptRequests%", f"⟨{whole}, {held}⟩")


def behaved(plan: dict, older: str) -> str:
    """The claim about a closure on which properties or fair requests hold by the one reading of the fairness."""
    text = f"""theorem safety : SafeB subject model scope [] [] ∧ ∀ f ∈ behaving.goals, f.refined.Holds behaving.refined.steps :=
  baseB behavior_bound ({older}) (inside starts c) opens m
"""
    held = "safety.1"
    for i in reversed(range(len(plan["keeping"]))):
        held = with_request(plan, i, f"requestB behavior_bound {held} safety.2 starts c")
    for i in reversed(range(len(plan["holding"]))):
        checked = (f".rows placed{i} w_ j{i}_ begins{i}" if plan.get("layeredBehavior") else f".whole judged{i}")
        held = f"(checkedPropertyB behavior_bound {held} starts c ({checked}))"
    return text + claimed(plan, ".holds keptProperties% keptRequests%", held)


def safe(plan: dict, proof: str, reached: str) -> str:
    """The claim about a closure that `proof` says is safe. `reached` says that it has every reachable state,
    or with constraints every state within them."""
    if plan["confined"]:
        proof = f"((safeQ_nil confined_bound).mpr ({proof}))"
        for i in reversed(range(len(plan["within"]))):
            proof = f"(holdsQ confined_bound {proof} {reached} confined{i})"
        return claimed(plan, ".holds boundsKept%", proof)
    if not (plan["temporal"] or plan["past"] or plan["branching"] or plan["chances"]):
        return claimed(plan, ".safe", proof)
    # The properties go before the proof one by one, the last of the source first.
    proof = f"((safeT_nil judged_bound).mpr ({proof}))"
    for i in reversed(range(len(plan["holding"]))):
        proof = f"(holdsT_each judged_bound {proof} judged{i})"
    if plan["chances"]:
        proof = f"((safeP_nil past_bound).mpr {proof})"
        if plan["unlikely"]:
            return claimed(plan, ".refuted chanceFailing% chanceStart%", f"violationD_in prob_bound {proof} {reached} chance0")
        proof = f"((safeD_nil prob_bound).mpr {proof})"
        for i in reversed(range(len(plan["odds"]))):
            proof = f"(holdsD_in prob_bound {proof} {reached} chance{i})"
        return claimed(plan, ".holds chanceHolding%", proof)
    if plan["past"] or plan["branching"]:
        proof = f"((safeP_nil past_bound).mpr {proof})"
        for i in reversed(range(len(plan["recalled"]))):
            proof = f"(holdsP_in past_bound {proof} {reached} recalled{i})"
        if plan["past"]:
            return claimed(plan, ".holds holding% recalled%", proof)
        if plan["forked"]:
            return claimed(plan, ".refuted forkFailing% forkShown%", f"violationW_in branch_bound {proof} {reached} fork0")
        proof = f"((safeW_nil branch_bound).mpr {proof})"
        for i in reversed(range(len(plan["forks"]))):
            proof = f"(holdsW_in branch_bound {proof} {reached} fork{i})"
        return claimed(plan, ".holds holding% recalled% forkHolding%", proof)
    return claimed(plan, ".holds holding%", proof)


def each_state(tree: str, predicate: str, rows: int, batch: int) -> str:
    """Release each kernel reduction before checking the next group of states."""
    if rows <= batch:
        return f"(kernel_rfl% : {tree}.every {predicate} = true)"
    piece = "?_"
    while rows > batch:
        piece = f"(EachState.node {piece} ?_ {piece})"
        rows //= 2
    return f"""by
  refine {piece}
  all_goals try unfold EachState
  all_goals as_aux_lemma => exact kernel_rfl%"""


LOOP_STEPS = 32


def loop_rows(plan: dict) -> dict[str, int]:
    """Row positions only schedule splits. Lean checks each actual way."""
    rows: dict[str, int] = {}
    for n, size in plan["loopSizes"]:
        if size <= LOOP_STEPS or not 0 <= n < plan["states"]:
            continue
        lo, hi, path = 0, plan["states"], ""
        while (mid := (lo + hi) // 2) != n:
            if n < mid:
                hi, path = mid, path + "0"
            else:
                lo, path = mid + 1, path + "1"
        rows[path] = max(rows.get(path, 0), size)
    return rows


def closure(plan: dict) -> tuple[str, dict[str, str], str]:
    """A closed state set as a search tree: definitions, one theorem per subtree, and the join."""
    depth = 0
    while ((plan["ms"] * KERNEL_RATE / 2 ** depth > PART_SECONDS
            or (plan.get("layeredBehavior") and plan["states"] > 64 * 2 ** depth))
           and plan["states"] > 2 ** (depth + 2) and depth < DEPTH):
        depth += 1
    # The safety sample does not measure replay of the products at each state.
    suffixes = plan.get("suffixes", [])
    layered = list(state_checks(plan).values()) if plan.get("layeredBehavior") else []
    if suffixes:
        depth = max(depth, min(DEPTH, (plan["states"] // 4).bit_length()))
    # A model with constraints must also admit each state, and may exclude only sound ones.
    clean, node, check, good, first, proof, step_proof = (
        ("CleanC context", "CleanC.node", "Tree.every (goodC context t)", "goodC context", "startsC context t",
         "safeC bound starts c", "Tree.safeSC bound starts c h") if plan["constrained"] else
        ("Clean context.base", "Clean.node", "clean context.base t", "good context.base",
         "context.base.starts.all t.has", "safeC_of_safe (safe bound starts c)", "Tree.safeS bound rfl starts c h"))
    inner = [at for d in reversed(range(depth)) for at in turns(d)]
    data = f'closureTable "cert.json" {depth}\n'
    data += f"theorem starts : {first} = true := kernel_rfl%\n"
    if suffixes or layered:
        data += OPENS.replace("mapped", "entire")
        parts = {f"Part{at}": "" for at in turns(depth)}
        join = ""
        # Share one reduction of judging.base.look across safety, step properties and
        # temporal products. Spell out heldAt with that same projection. The kernel
        # checks definitional equality to stepped.heldAt when extracting h below.
        if layered:
            data += "".join(test.declarations for test in layered)
            checks = ", ".join(test.predicate for test in layered)
        else:
            keys = " ".join(json.dumps(plan["holding"][i]) for i in suffixes)
            data += f'behaviorProofs "temporal.json" {keys}\n'
            for n, i in enumerate(suffixes):
                # holdingAt% reads the request during elaboration. Bind the same
                # occurrence for the row predicate and its final proof in Verify.
                data += (f"def suffixAt{n} : Occurrence := holdingAt% {i}\n"
                         f"noncomputable def passes{i} : V → Bool := "
                         f"BehaviorProof.checkAt judging suffixAt{n} suffixProof{n}\n")
            checks = ", ".join(f"passes{i}" for i in suffixes)
        data += f"""noncomputable def checks : List (V → Bool) :=
  [good judging.base t,
   (fun v => match judging.base.look v with | .ok (ws, _) => ws.all (stepped.keeps v) | _ => false),
   goodR entire t, {checks}]
noncomputable def passes (v : V) : Bool := checks.all (· v)
"""
        # Each reduction retains the products of every conjunct for every
        # state it visits. Keep at most a node and its two children together
        # so parallel parts can release those reductions between declarations.
        loops = plan.get("loopRows", {})
        requests = ", ".join(f"(suffixAt{n}, suffixProof{n})" for n in range(len(suffixes)))

        def steps(count: int) -> str:
            if count <= LOOP_STEPS:
                return "?_"
            half = count // 2
            return f"(BehaviorProof.both {half} {steps(half)} {steps(count - half)})"

        def state(at: str) -> str:
            if at not in loops:
                return "?_"
            return f"(BehaviorProof.together judging (checks.take 3) [{requests}] _ ?_ {steps(loops[at])})"

        def piece(at: str, rows: int) -> str:
            if rows <= 3 and not any(p.startswith(at) for p in loops):
                return "?_"
            left, right = piece(at + "0", rows // 2), piece(at + "1", rows // 2)
            return f"(EachState.node {left} {state(at)} {right})"

        def split(term: str) -> str:
            return f"""by
  refine {term}
  all_goals try unfold EachState
  all_goals as_aux_lemma => exact kernel_rfl%"""
        for at in turns(depth):
            term = piece(at, plan["states"] >> depth)
            check_rows = split(term) if term != "?_" else f"(kernel_rfl% : t{at}.every passes = true)"
            parts[f"Part{at}"] += f"theorem j_{at} : EachState passes t{at} := {check_rows}\n"
        for at in inner:
            right = (at + "1").ljust(depth, "0")
            proof = split(state(at)) if at in loops else "kernel_rfl%"
            parts[f"Part{right}"] += f"theorem k_{at} : passes v{at} = true := {proof}\n"
            join += (f"theorem j_{at} : EachState passes t{at} := "
                     f"EachState.node j_{at}0 k_{at} j_{at}1\n")
        join += """theorem c : Clean context.base t t := EachState.atIndex (f := good judging.base t) checks 0 kernel_rfl% j_
theorem h : Held stepped t := EachState.atIndex (f := stepped.heldAt) checks 1 kernel_rfl% j_
theorem m : Refines entire t t := EachState.atIndex (f := goodR entire t) checks 2 kernel_rfl% j_
"""
        # A layered proof needs the shared way table and a separate judgment per product.
        for index, test in enumerate(layered, 3):
            join += (f"theorem {test.each}_ : EachState {test.predicate} t := "
                     f"EachState.atIndex checks {index} kernel_rfl% j_\n")
        for n, i in enumerate(suffixes):
            join += f"""theorem judged{i} : provesBehavior judging suffixAt{n} t suffixProof{n} = true :=
  provesBehavior_of_each (p := suffixProof{n}) (c := judging) (k := suffixAt{n})
    checks {n + 3} kernel_rfl% kernel_rfl% kernel_rfl% j_
"""
    else:
        # Include the requests whose specs state a fairness when the claim is about one.
        of = "entire" if plan["fair"] or plan["behavior"] else "mapped"
        parts = {}
        if plan["maps"] and not plan["constrained"]:
            # Use one projection of the program so checkRow and goodR share Program.look.
            data += f"noncomputable def together := checkRow {of}.steps t (goodR {of} t)\n"
            for at in turns(depth):
                rows = each_state(f"t{at}", "together", plan["states"] >> depth, 16)
                parts[f"Part{at}"] = f"""theorem rows{at} : EachState together t{at} := {rows}
theorem checked{at} : Clean context.base t t{at} ∧ Held stepped t{at} ∧ Refines {of} t t{at} :=
  checkedRows (s := {of}.steps) (passes := goodR {of} t) rows{at}
theorem c{at} : Clean context.base t t{at} := checked{at}.1
theorem h{at} : Held stepped t{at} := checked{at}.2.1
theorem m{at} : Refines {of} t t{at} := checked{at}.2.2
"""
        else:
            for at in turns(depth):
                part = f"theorem c{at} : {clean} t t{at} := (kernel_rfl% : {check} t{at} = true)\n"
                if plan["steps"]:
                    part += f"theorem h{at} : Held stepped t{at} := (kernel_rfl% : t{at}.every stepped.heldAt = true)\n"
                if plan["maps"]:
                    part += (f"theorem m{at} : Refines {of} t t{at} := "
                             f"(kernel_rfl% : t{at}.every (goodR {of} t) = true)\n")
                parts[f"Part{at}"] = part
        join = "".join(f"theorem c{at} : {clean} t t{at} := {node} c{at}0 "
                       f"(kernel_rfl% : {good} t v{at} = true) c{at}1\n" for at in inner)
        if plan["steps"]:
            proof = step_proof
            join += "".join(f"theorem h{at} : Held stepped t{at} := Held.node h{at}0 "
                            f"(kernel_rfl% : stepped.heldAt v{at} = true) h{at}1\n" for at in inner)
        if plan["maps"]:
            proof = "Tree.safeRC bound starts c h opens m" if plan["constrained"] else "Tree.safeR bound rfl starts c h opens m"
            data += OPENS.replace("mapped", of)
            join += "".join(f"theorem m{at} : Refines {of} t t{at} := Refines.node m{at}0 "
                            f"(kernel_rfl% : goodR {of} t v{at} = true) m{at}1\n" for at in inner)
    if not layered and (plan.get("continuation") or any(plan[kind] for kind in (
            "temporal", "past", "branching", "chances", "confined", "behavior"))):
        judges = judgements(plan, depth, sliced=False)
        join += joined(plan, "(reached_mem starts c)")
        if depth:
            parts |= judges
        else:
            parts["Part"] += "".join(judges.values())
    if plan["behavior"] or plan["fair"]:
        data += "".join(KEPT.format(i=i, key=json.dumps(key)) for i, key in enumerate(plan["keeping"]))
        if plan.get("fairPieces"):
            extra, checks = fair_pieces(plan, depth)
            parts |= extra
            join += checks
        elif plan["keeping"]:
            parts |= keepings(plan)
        older = "Tree.safeS step_bound rfl starts c h"
        return data, parts, join + (behaved(plan, older) if plan["behavior"] else
                                    kept(plan, older, "safeR_of_safeF safety.1"))
    return data, parts, join + safe(plan, proof, "(insideC starts c)" if plan["constrained"] else "(reached_mem starts c)")


# When a step list is present, readS loads the initializer twice, first in readC,
# then in the table linked with the step predicates. Check the first equality in
# Subject. Bound imports it and still checks the second load and the whole scope.
INITIAL = "theorem initial : readC subject model = .ok context := kernel_rfl%\n"


def initial_pieces(cuts: list[list[int]]) -> tuple[str, str]:
    """Check both executions of init against the ordered starts, one choice range at a time."""
    def run(name: str, program: str, place: str) -> str:
        text = f"""theorem {name}Choice : Loads.focus {program} budget [] [] (.call {place} []) =
    some first := kernel_rfl%
"""
        i = a = 0
        pieces = []
        for index, (n, k) in enumerate(cuts):
            piece = f"{name}Piece{index}"
            text += (f"theorem {piece} : Loads.Piece {program} first context.base.starts "
                     f"{i} {n} {a} {k} := Loads.piece kernel_rfl%\n")
            pieces.append(piece)
            i += n
            a += k
        joined = neighbours("Loads.Piece.join", pieces)
        return text + f"""theorem {name} : Loads.initial {program} {place} = .done context.base.starts false :=
  Loads.ran {name}Choice {joined} kernel_rfl% kernel_rfl%
"""

    base = """def place : Nat := initOf%
def first : Loads.Choice := firstChoice%
theorem around : Loads.AroundC subject model context place :=
  Loads.aroundC askedOf% kernel_rfl% fun _ => kernel_rfl%
""" + run("entered", "context.base.prog", "place")
    table = """def linked : Sym.Judged := judgedOf%
theorem aroundTable : Sym.AroundS subject model linked := fun _ => kernel_rfl%
""" + run("reentered", "linked.table.prog", "linked.place")
    return base, table + """theorem initialized : readS subject model = .ok stepped :=
  (Sym.boundS (Loads.boundC (scope := scope) around entered nofun kernel_rfl%)
    aroundTable kernel_rfl% reentered nofun).1
"""


def after_initial(plan: dict, bound: str) -> str:
    """Rewrite with the reader equations. Unfolding readS instead can force readC again."""
    readers = ["initialized"] if plan.get("loads") else ["readS", "initial"]
    if plan["maps"]:
        readers.insert(0, "readR")
    if plan["confined"]:
        readers.insert(0, "readQ")
    elif plan["temporal"] or plan["past"] or plan["branching"] or plan["chances"]:
        readers.insert(0, "readT")
        if plan["past"] or plan["branching"] or plan["chances"]:
            readers.insert(0, "readP")
        if plan["branching"] or plan["chances"]:
            readers.insert(0, "readW")
        if plan["chances"]:
            readers.insert(0, "readD")
    proof = f"by rewrite [{', '.join(readers)}]; exact kernel_rfl%"
    return bound.replace("kernel_rfl%", proof, 1)


def loop_proofs(plan: dict) -> tuple[dict[str, str], set[str]]:
    """Split long continuation reductions in their slot file. A size only
    determines cuts. Lean gets the actual edges from the tree and way map."""
    depth = plan["depth"]
    sizes: dict[str, int] = {}
    for position, length in plan.get("loopSizes", []):
        lo, hi, path = 0, plan["states"], ""
        while len(path) < depth and (mid := (lo + hi) // 2) != position:
            if position < mid:
                hi, path = mid, path + "0"
            else:
                lo, path = mid + 1, path + "1"
        sizes[path] = sizes.get(path, 0) + length

    def split(n: int) -> str:
        if n <= LOOP_STEPS:
            return "?_"
        k = n // 2
        return f"(Fast.Continuation.both {k} {split(k)} {split(n - k)})"

    proofs: dict[str, str] = {}
    restored = set()
    for at in turns(depth):
        # The separator following this slice lives in the same file.
        paths = [at]
        if left := at.rstrip("1"):
            paths.append(left[:-1])
        if any(sizes.get(path, 0) > LOOP_STEPS for path in paths):
            for path in paths:
                tag, claim, value, rule = (("c", "Covered", "t", "complete") if path == at else
                                           ("s", "Stepped", "v", "single"))
                name = f"{tag}_{path}"
                restored.add(name)
                proofs[at] = proofs.get(at, "") + f"""theorem full_{name} : Fast.WithSteps.{claim} program proceed t_ {value}_{path} := by
  refine Fast.Continuation.{rule} (c := continuing) (paths := paths) {name} {split(sizes.get(path, 0))}
  all_goals as_aux_lemma => exact kernel_rfl%
"""
    return proofs, restored


def slices(plan: dict, batches: dict[str, list[str]],
           quarters: dict[str, str] | None = None) -> dict[str, tuple[set[str], str]]:
    """Modules for a closure by slot. Keep the individual commands for splitting a costly batch."""
    depth, paths, held = plan["depth"], turns(plan["depth"]), plan["constrained"]
    table_cmd, verb, space, of = (("tablec", "slicec_each", "FastC", "context") if held else
                                  ("table", "slice", "Fast", "program"))
    step_only = plan["steps"] and not plan["maps"] and not held
    if plan["maps"] or step_only:
        # Share one reduction of Program.look between closure, steps and every refinement.
        verb = "refineslice constrained" if held else "refineslice plain"
        if not held and plan["listedSteps"]:
            # A single source may have many expensive step properties per successor.
            table_cmd, verb = "tablec", "refineslice listed"
        space, of = "Fast.Joint", "true mapped" if held else "false mapped"
    paired = held and plan["maps"] and bool(plan.get("responsePieces") and plan["within"])
    separate = state_checks(plan, paired_response=paired)
    if paired:
        # Share that reduction with one response. Keep any other products independent.
        verb, space, of = "responseSlice waiting0", "Fast.Responding", "mapped waiting0"
    judges = judgements(plan, depth, sliced=True, paired_response=paired)
    # Keep at most one product in memory while checking the slot table.
    along = separate.get("Product0") if depth and plan["maps"] and not held and plan["route"] == "slots" else None
    if along:
        verb, space, of = f"alongslice {along.predicate}", "Fast.Along", f"mapped {along.predicate}"
    continuing = depth > 0 and "Continuation" in separate and not (held or plan["steps"] or plan["maps"])
    if continuing:
        verb, space, of = "sliceWith proceed", "Fast.WithSteps", "program proceed"
    loops, restored = loop_proofs(plan) if continuing else ({}, set())

    def ready(name: str) -> str:
        return f"full_{name}" if name in restored else name

    # A listed slice can still exceed a process budget after all commands
    # have been separated. Its per-state table names both children too.
    split_listed = (depth > 0 and verb == "refineslice listed" and plan["states"] >= 2 * len(paths)
                    and plan["ms"] * KERNEL_RATE > len(paths) * JOB_SECONDS / 2)
    joins = "".join(f"theorem {'combined' if along and not at else 'c_' + at} : {space}.Covered {of} t_ t_{at} := "
                    f"{space}.Covered.node {ready('c_' + at + '0')} {ready('s_' + at)} {ready('c_' + at + '1')}\n"
                    for d in reversed(range(depth + int(split_listed))) for at in turns(d))
    if along:
        joint = (joins + "theorem c_ : Fast.Joint.Covered false mapped t_ t_ := combined.1\n"
                 + f"theorem {along.each}_ : EachState {along.predicate} t_ := combined.2\n")
        joins = ""
    first, whole = (("FastC.starts context t_", "FastC.safe bound starts c_") if held else
                    ("Fast.hits t_ program.starts", "safeC_of_safe (Fast.safe bound starts c_)"))
    # Listed steps need both children of a singleton. temporalTable stops at the singleton.
    if not held and plan["holding"] and verb != "refineslice listed":
        table_cmd = "temporalTable"
    table, bound, steady = f'{table_cmd} "cert.json"\n', bounded(plan, FAST), lambda at: ""
    root = "c_"
    if paired:
        if not depth:
            table += separate["Confine0"].declarations
        joins += judges.pop("Confine0")
        root = "c_.1"
    if plan["maps"]:
        joins += OPENS
        rule = "FastC.safeR bound" if held else "Fast.safeR bound rfl"
        whole = f"{rule} starts {root}.1 {root}.2.1 opens {root}.refines"
    elif step_only:
        # Joint also works with no refinement requests. Keep the original
        # StepContext and use just the closure and Held projections.
        table += "def _root_.mapped : RefineContext := ⟨stepped, [], []⟩\n"
        whole = "Fast.safeS bound rfl starts c_.1 c_.2.1"
    elif plan["steps"]:
        joins += "".join(f"theorem h_{at} : Held stepped t_{at} := Held.node h_{at}0 r_{at} h_{at}1\n"
                         for d in reversed(range(depth)) for at in turns(d))
        whole = "FastC.safeS bound starts c_ h_"
        steady = lambda at: f'heldslice "{at}"\n'  # noqa: E731
    elif continuing:
        # The closure proves both the slots and the original state predicate.
        table += separate["Continuation"].declarations + """noncomputable def proceed (v : V) (ws : List V) : Bool :=
  continuing.fairness.answered v && continuing.goesOnWith paths v ws
"""
        joins += "theorem w_ : EachState goes t_ := c_.2\n"
        if loops:
            table += "noncomputable def aside := Fast.Continuation.rest continuing paths\n"
        whole = "safeC_of_safe (Fast.safe bound starts c_.1)"
        del judges["Continuation"]
    body = f"{root}.1" if plan["maps"] or step_only or continuing else "c_"
    reached = f"(Fast.reached starts {body})"
    if plan["route"] == "slots" and "Product0" in separate:
        # The raw transition checks need the closure itself as well as reachability.
        temporal = PAIRED_PROOFS + "".join(JUDGED_SLOT.format(i=i, reached=reached, body=body)
                                           for i in range(len(plan["holding"])))
    else:
        temporal = joined(plan, reached)
    proof = (joins + f'theorem starts : {first} (starts% "starts.json") = true := kernel_rfl%\n' +
             temporal + safe(plan, whole, f"(FastC.inside starts {body})" if held else reached))
    if depth == 0:
        return {"Verify": (set(), table + bound + f'{verb} "slots_.json" ""\n' + steady("") +
                           "".join(judges.values()) + proof)}
    # A constrained hint can evaluate the invariant on each excluded successor.
    # Give each slice its own writer so one expensive range cannot time out the
    # other slices assigned to that worker. The scheduler still bounds concurrency.
    count = len(paths) if held else min(SMALL, len(paths))
    firsts = [i * len(paths) // count for i in range(count + 1)]
    if plan["listedSteps"]:
        first, second = initial_pieces(plan["loads"]) if plan.get("loads") else (INITIAL, "")
        table += first
        bound = second + after_initial(plan, bound)
    modules = {"Subject": (set(), table), "Bound": ({"Subject"}, bound)}
    data = "Subject"
    if paired:
        # Keep the response certificate out of the table writer's peak.
        data = "Confine0Data"
        modules[data] = ({"Subject"}, separate["Confine0"].declarations)
    # Share one import of the table across up to four slices from the same slot writer.
    # Keep at least four parts on small tables and never combine constrained slices.
    # A slice that also checks a product is not combined either: a module of several
    # can pass the CPU limit of a process, and all of its work is then done again.
    width = 1 if along else min(4, max(1, len(paths) // max(4, count)))
    # Even a single state can exceed a process budget. When the estimated
    # mean leaves less than half the budget for variation, divide wide choices.
    divide = verb == "slicec_each" and plan["ms"] * KERNEL_RATE > len(paths) * JOB_SECONDS / 2
    parts = set()
    for i, (a, b) in enumerate(zip(firsts, firsts[1:])):
        modules[f"Slots{i}"] = (set(), f"run_cmd do Select.slots {depth} {a} {b - a}\n")
        if split_listed:
            for at in paths[a:b]:
                for suffix, side in (("a", "Left"), ("b", "Right")):
                    part = f"Part{at}{suffix}"
                    parts.add(part)
                    modules[part] = ({data, f"Slots{i}"}, f'{verb}{side} "slots_{at}.json" "{at}"\n')
            continue
        for start in range(a, b, width):
            part = f"Part{paths[start]}"
            parts.add(part)
            needs = {data, f"Slots{i}"}
            if divide:
                at = paths[start]  # constrained slices always have width one
                args = f'"slots_{at}.json" "{at}"'
                # Use the existing names for a twice-split part, so a
                # failed child remains a replay failure on this slice.
                choices = [part + suffix for suffix in ("aa", "ab", "ba", "bb")]
                for q, child in enumerate(choices):
                    if quarters is not None:
                        quarters[child] = f"slots_{at}.json"
                    modules[child] = (needs, f"slicec_quarter {args} {q}\n")
                modules[part] = (needs.union(choices), f"slicec_join {args}\n" + steady(at))
                continue
            commands = []
            for at in paths[start:min(start + width, b)]:
                command = "sliceWith aside" if at in loops else verb
                commands.append(f'{command} "slots_{at}.json" "{at}"\n' + steady(at) + loops.get(at, ""))
            modules[part] = (needs, "".join(commands))
            if len(commands) > 1:
                batches[part] = commands
    # Keep each temporal check on the same slices as the closure. Joining the leaves
    # still requires every slice, including the state between each pair of subtrees.
    # Keep at least four modules per predicate on larger tables. Their
    # commands are independent of the slot writer, even under constraints.
    levels = min(2, max(0, depth - 2))
    for name, body in judges.items():
        if name in separate:
            check = separate[name]
            modules[name + "Data"] = ({"Subject"}, check.declarations)
            if along and name == "Product0":
                for part in parts:
                    modules[part][0].add(name + "Data")
                modules[name] = (parts, joint)
                continue
            checks = set()
            for prefix in turns(depth - levels):
                part = f"{name}At{prefix}"
                commands = [check.leaf(prefix + suffix) for suffix in turns(levels)]
                checks.add(part)
                modules[part] = ({name + "Data"}, "".join(commands))
                if len(commands) > 1:
                    batches[part] = commands
            modules[name] = (checks, body)
        else:
            modules[name] = ({"Subject"}, body)
    modules["Verify"] = ({"Bound", *judges, *parts}, proof)
    return modules


TRACE = """def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
"""


def states_of(plan: dict) -> str:
    """What `bound` says about the states."""
    return f"(boundC_of_boundS {step_bound(plan)})" if plan["steps"] else "bound"


def spans(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A trace in spans of consecutive steps, joined end to end."""
    # A claim with step properties takes the route of constraints, of which it may have none.
    steps, held = plan["states"] - 1, plan["constrained"] or plan["steps"]
    of, bound = "context.base" if held else "program", bounded(plan, FAST)
    count = max(1, min(SMALL, steps, round(plan["ms"] * KERNEL_RATE / SPAN_SECONDS)))
    cuts = [i * steps // count for i in range(count + 1)]
    parts = {f"Part{i}": f"theorem span{i} : Span {of} trace {a} {b - a} := "
                         f"span (ns := placesOf% {a} {b - a}) kernel_rfl%\n"
             for i, (a, b) in enumerate(zip(cuts, cuts[1:]))}
    joined = "span0"
    for i, (a, b) in list(enumerate(zip(cuts, cuts[1:])))[1:]:
        joined = f"(Span.join (n := {a}) (k := {b - a}) {joined} span{i})"
    checked = f"(n := {steps}) {states_of(plan)} {joined} kernel_rfl% kernel_rfl%"
    # The last premise is that the constraints admit the whole trace.
    proof = claimed(plan, ".violation trace failure", f"replayedC {checked} kernel_rfl%" if held
                    else f"violationC_of_violation (replayed {checked})")
    if count == 1:
        return {"Verify": (set(), TRACE + bound + parts["Part0"] + proof)}
    return {"Subject": (set(), TRACE), "Bound": ({"Subject"}, bound),
            **{name: ({"Subject"}, body) for name, body in parts.items()},
            "Verify": ({"Bound", *parts}, proof)}


def neighbours(lemma: str, names: list[str]) -> str:
    """One proof from those of neighbours, joined from the left."""
    whole = names[0]
    for name in names[1:]:
        whole = f"({lemma} {whole} {name})"
    return whole


# Bound the work in each Lean module independently of how its equations share reductions.
SYM_PART_NODES = 12_000
SYM_PART_CLAIMS = 12
# The kernel retains reductions until the declaration ends. Aim for several
# independent declarations in a large module, even when the writer cut coarsely.
SYM_REDUCTION_NODES = SYM_PART_NODES // 4


def cert_nodes(term: object) -> int:
    """Number of JSON nodes in a certificate subtree."""
    count, todo = 0, [term]
    while todo:
        item = todo.pop()
        count += 1
        if isinstance(item, list):
            todo.extend(item)
    return count


def frame_cut(frame: object) -> int | None:
    """Balance the children of a top-level move (Enc Frame and encCase in SymHint)."""
    match frame:
        case [0, _, _, _, _, [1, _, [_, _, *_] as children], _, _]:
            sizes = [cert_nodes(child) for child in children]
            total = sum(sizes)
            left, best, cut = 0, total, None
            for i, size in enumerate(sizes[:-1], 1):
                left += size
                difference = abs(total - 2 * left)
                if difference < best:
                    best, cut = difference, i
            return cut
        case _:
            return None


class SymbolicClaim(NamedTuple):
    family: str | None
    name: str
    test: str
    weight: int
    proof: str = "kernel_rfl%"


SymbolicParts = tuple[dict[str, tuple[set[str], str]], dict[str, list[SymbolicClaim]]]


def pack_claims(claims: list[SymbolicClaim]) -> list[list[SymbolicClaim]]:
    """Group consecutive symbolic theorems into Lean modules bounded by node weight and count."""
    batches: list[list[SymbolicClaim]] = []
    total = 0
    for claim in claims:
        if not batches or len(batches[-1]) >= SYM_PART_CLAIMS or total + claim.weight > SYM_PART_NODES:
            batches.append([])
            total = 0
        batches[-1].append(claim)
        total += claim.weight
    return batches


def render_claims(claims: list[SymbolicClaim]) -> str:
    """Let two neighbouring equations share the kernel's reduction cache for one declaration.

    Keep the original theorem names and types for the joins. Render each half afresh on a
    resource split, so even a pair can fall back to two independent kernel checks.
    """
    lines = []
    i = 0
    while i < len(claims):
        left = claims[i]
        i += 1
        if left.family is None or i == len(claims) or claims[i].family != left.family:
            lines.append(f"theorem {left.name} : {left.test} = true := {left.proof}\n")
            continue
        right = claims[i]
        i += 1
        pair = f"pair_{left.name}"
        lines.append(f"private theorem {pair} : {left.test} = true ∧ {right.test} = true := ⟨kernel_rfl%, kernel_rfl%⟩\n"
                     f"theorem {left.name} : {left.test} = true := {pair}.1\n"
                     f"theorem {right.name} : {right.test} = true := {pair}.2\n")
    return "".join(lines)


# What `SymSubject.lean` has besides if the claim covers step properties. The writer's hint has no table for
# them, so it gets the one that the source gives.
SYM_HINT = 'def hint : Hint := sym% "sym.json" "hint"\n'
SYM_STEPPED = """def judged : Judged := judgedOf%
def hint : Hint := { (sym% "sym.json" "hint" : Hint) with steps := judged.table.prog }
def edges : EdgeCert := sym% "sym.json" "edges"
def judgedStart : Cert Landing := sym% "sym.json" "table"
def judgedSubs : Subs Landing := sym% "sym.json" "tableSubs"
def judgedPick : List Pick := sym% "sym.json" "tablePick"
"""
# The requests of `refines`, each with the table that the loader links for it and with a certificate of its own.
SYM_MAPPED = "def requested : List (Occurrence × Standing) := standings%\n"
SYM_REQUEST = """def refined{i} : Refined := refinedOf% {i}
def map{i} : MapCert := sym% "sym.json" "map{i}"
"""
# The one entry of `rankings` that the claim is about, linked, with the invariant and the quotients that it needs.
SYM_RANKED = """def settings : Rankings := rankings%
def ranked : Ranked := rankedOf%
def hint : Hint := { (sym% "sym.json" "hint" : Hint) with steps := ranked.table }
def quots : List (Int × Atom) := sym% "rank.json" "quots"
def rank : RankCert := sym% "rank.json" "rank"
def rankHint : Hint := { hint with quots }
"""
RANKING_CLAIM = """theorem ranks : RankCheck context rankHint ranked rank where
{fields}  part := kernel_rfl%
theorem from_source : rankedOf subject model rankPlace% = .ok (settings, ranked) := kernel_rfl%
theorem verified : RankingStatementV11.Claim subject model scope% slots% rankings% rankSource% (pendingOf subject model) :=
  RankingStatementV11.claim (coverage := scope) kernel_rfl%
    (Sym.live hint quots around same_scope starts steps from_source rfl ranks)
"""
SYM_BOUND = """theorem properties : AroundS subject model judged := fun _ => kernel_rfl%
theorem numbers : numbered 0 judged.setting.names judged.preds = some judged.properties := kernel_rfl%
theorem first_judged : startRest judged.states judged.place judgedPick = true := kernel_rfl%
"""


def symbolic(plan: dict, cert: dict, rank: dict | None = None) -> SymbolicParts:
    """A proof that lists no state: the source around its starts, then the pieces of the two checks, of two
    more if the claim covers step properties, and of five for each request if it covers `refines`. `cert`
    says where to cut. The joins hold only if the pieces cover everything."""
    count = len(cert["mapParts"]) if plan["maps"] and not plan["past"] else 0
    named = ", ".join(f"refined{i}" for i in range(count))
    asking = f"theorem requests : AroundR subject model .finite requested [{named}] := aroundR kernel_rfl%\n"
    return symbolic_parts(plan, cert, rank, asking)


def reduction_ranges(groups: list, p: int, q: int, top_weight: int) -> Iterator[tuple[int, int, int]]:
    """Split only between actual parts. Keep the writer's endpoints, including empty tails."""
    # Each group also checks its own top and the list containing its selected parts.
    fixed = sum(cert_nodes(top) + 1 for top, _ in groups) or top_weight
    # One interval applies to every group. Charge each column across all groups
    # without walking the padding out to the longest group in the certificate.
    sizes: list[int] = []
    for _, subs in groups:
        for i, sub in enumerate(subs[p:q]):
            if i == len(sizes):
                sizes.append(0)
            sizes[i] += cert_nodes(sub)
    start, weight = p, 0
    for i, size in enumerate(sizes, p):
        if weight and weight + size > SYM_REDUCTION_NODES:
            yield start, i, fixed + weight
            start, weight = i, 0
        weight += size
    yield start, q, fixed + weight


def symbolic_parts(plan: dict, cert: dict, rank: dict | None, asking: str) -> SymbolicParts:
    """Generate the proof pieces. The surrounding proof binds the requests to its source reading."""
    mapping = plan["maps"] and not plan["past"]
    stepping, count = "edges" in cert, len(cert["mapParts"]) if mapping else 0
    modules = {"Subject": (set(), ""), "Bound": ({"Subject"}, """theorem around : AroundC subject model context place :=
  aroundC asked kernel_rfl% fun _ => kernel_rfl%
theorem same_scope : context.base.scope = scope := kernel_rfl%
theorem first_start : startRest context place pick = true := kernel_rfl%
""" + (SYM_BOUND if stepping else "") + (asking if mapping else ""))}
    pending: list[SymbolicClaim] = []

    def theorem(name: str, claim: str, weight: int, family: str | None = None) -> str:
        pending.append(SymbolicClaim(family, name, claim, weight))
        return name

    def frames(name: str, of: str, terms: list, ranges: list) -> str:
        names = []
        for i, (a, b) in enumerate(ranges):
            test = f"decided (tables context.base.prog hint) {of} {a:d} {b:d}"
            weight = cert_nodes(terms[a:b])
            proof = "kernel_rfl%"
            # A singleton larger than an even share of a batch cannot be cut between frames.
            if b == a + 1 and weight > SYM_PART_NODES // SYM_PART_CLAIMS:
                cut = frame_cut(terms[a])
                if cut is not None:
                    proof = (f"by\n  refine decided_halves {cut} (i := {a:d}) ?_ ?_\n"
                             "  all_goals as_aux_lemma => exact kernel_rfl%")
            names.append(f"{name}{i}")
            pending.append(SymbolicClaim(None, names[-1], test, weight, proof))
        return neighbours("decided_join", names) if names else "kernel_rfl%"

    def pieces(name: str, run: str, args: str, top: object, groups: list, ranges: list) -> str:
        """Ranges of groups, each with ranges of parts."""
        top_weight = cert_nodes(top)
        per_claim = SYM_PART_NODES // SYM_PART_CLAIMS
        joins, i = [], 0
        for a, (b, parts) in ranges:
            names = []
            for p, q in parts:
                for lo, hi, weight in reduction_ranges(groups[a:b], p, q, top_weight):
                    test = f"{run} {args} {a:d} {b:d} {lo:d} {hi:d}"
                    # Pairing the subdivisions would retain the same large reduction cache.
                    # Keep large fills separate unless recomputing the common run
                    # would itself cost at least a full claim's share.
                    share = top_weight > 0 and (weight <= per_claim or 2 * top_weight >= per_claim)
                    family = name if share and (lo, hi) == (p, q) else None
                    names.append(theorem(f"{name}{i}", test, weight, family))
                    i += 1
            joins.append(neighbours(f"{run}_parts", names))
        return neighbours(f"{run}_groups", joins)

    _, step_frames, step_top, step_subs, own_top, own_subs = cert["step"]
    begun = (frames("startframe", "startFrames", cert["startFrames"], cert["startFrameParts"]),
             pieces("first", "startRun", "context hint place startFrames start startSubs",
                    cert["start"], cert["startSubs"], cert["startParts"]))
    done = (frames("frame", "step.frames", step_frames, cert["frameParts"]),
            pieces("own", "stepOwn", "context hint step", own_top, own_subs, cert["ownParts"]),
            pieces("step", "stepRun", "context hint step", step_top, step_subs, cert["stepParts"]))
    stepped, proof = "", "Sym.safe hint around same_scope starts steps"
    if stepping:
        # `init` must run through on the table of the properties too. Then every step out of the invariant.
        _, edge_top, edge_subs = cert["edges"]
        begun_too = pieces("judge", "startRun", "judged.states anything judged.place [] judgedStart judgedSubs",
                           cert["table"], cert["tableSubs"], cert["tableParts"])
        kept = pieces("edge", "edgeRun", "context hint judged.properties edges",
                      edge_top, edge_subs, cert["edgeParts"])
        stepped = f"""theorem judged_starts : startCheck judged.states anything judged.place [] judgedStart judgedPick judgedSubs = true :=
  startCheck_of first_judged (k := 0) kernel_rfl% {begun_too} kernel_rfl%
theorem kept : edgeCheck context hint judged.properties edges = true := edgeCheck_of {kept} kernel_rfl%
"""
        proof = "Sym.safeS hint around same_scope starts steps anything properties numbers judged_starts rfl kept"
    mapped, maps = "", ".nil"
    for i in range(count):
        r, t = f"refined{i}", f"map{i}"
        _, image, seen_top, seen_subs, opened_top, opened_subs, moved_top, moved_subs = cert[t]
        _, _, _, next_top, next_subs, init_top, init_subs = image
        args = [
            ("next", f"{r} {t}.image", next_top, next_subs),
            ("init", f"{r} {t}.image", init_top, init_subs),
            ("seen", f"context hint {r} {t}", seen_top, seen_subs),
            ("opened", f"context hint place {r} {t}", opened_top, opened_subs),
            ("moved", f"context hint {r} {t}", moved_top, moved_subs),
        ]
        fields = "".join(
            f"  {name} := whole_of {pieces(f'{name}{i}x', f'{name}Run', given, m_top, m_subs, ranges)} kernel_rfl%\n"
            for (name, given, m_top, m_subs), ranges in zip(args, cert["mapParts"][i], strict=True))
        mapped += f"theorem mapped{i} : MapCheck context hint place {r} {t} where\n{fields}"
    for i in reversed(range(count)):
        maps = f"(.cons map{i} mapped{i} {maps})"
    outcome = ".safe"
    if plan["past"]:
        outcome = ".holds [] recalled%"
        proof = """by
    have places : pastJobs.map (·.at_) = recalled% := kernel_rfl%
    have proved := PastInduct.safeP (js := pastJobs) (proofs := histories) hint around kernel_rfl%
      starts steps kernel_rfl% (refineFree_sound kernel_rfl%) kernel_rfl% kernel_rfl%
    rw [same_scope, places] at proved
    exact proved"""
    elif mapping:
        proof = (proof.replace("Sym.safeS ", "Sym.safeSR ") if stepping else
                 "Sym.safeR hint (stepFree_sound (g := subject) (m := model) kernel_rfl%) around same_scope starts steps"
                 ) + f" requests {maps}"
    if rank is not None:
        # Each state is in order by itself, each step of `next` raises no rank, and each step of the helper lowers it.
        _, r_rest, r_near, r_help = rank["rank"]
        r_tracks = dict(rest=r_rest, near=r_near, help=r_help)
        ranking = RANKING_CLAIM.format(fields="".join(
            f"  {n} := all_of {pieces(f'{n}x', f'{n}Run', 'context rankHint ranked rank', r_tracks[n][1], r_tracks[n][2], rank[f'{n}Parts'])} kernel_rfl%\n"
            for n in ("rest", "near", "help")))
    part_claims: dict[str, list[SymbolicClaim]] = {}
    for batch in pack_claims(pending):
        part = f"Part{len(part_claims)}"
        part_claims[part] = batch
        modules[part] = ({"Subject"}, render_claims(batch))
    modules["Verify"] = (modules.keys() - {"Subject"}, f"""
theorem starts : startCheck context hint place startFrames start pick startSubs = true :=
  startCheck_of first_start (k := {len(cert["startFrames"])}) {" ".join(begun)} kernel_rfl%
theorem steps : stepCheck context hint step = true :=
  stepCheck_of (k := {len(cert["step"][1])}) {" ".join(done)} kernel_rfl%
""" + stepped + mapped + (claimed(plan, outcome, proof) if rank is None else ranking))
    return modules, part_claims


def initial_failure(plan: dict) -> dict[str, tuple[set[str], str]]:
    """Check a failure at one of many starts without quoting the full set."""
    subject = """def place : Nat := initOf%
def choice : Choice := firstChoice%
theorem around : Around subject model context.base place := fun _ => kernel_rfl%
theorem focused : focus context.base.prog budget [] [] (.call place []) = some choice := kernel_rfl%
"""
    modules = {"Subject": (set(), subject + TRACE)}
    first = 0
    proofs = []
    for i, (count, hit) in enumerate(plan["starts"]):
        want = "trace" if hit else "[]"
        proofs.append(f"piece{i}")
        modules[f"Part{i}"] = ({"Subject"}, f"theorem piece{i} : Starts context.base.prog choice "
                               f"{first} {count:d} {want} := starts kernel_rfl%\n")
        first += count
    joined = neighbours("Starts.join", proofs)
    proof = f"initialViolation (tr := trace) around kernel_rfl% focused {joined} kernel_rfl% rfl kernel_rfl%"
    modules["Verify"] = (set(modules), claimed(plan, ".violation trace failure", f"violationC_of_violation ({proof})"))
    return modules


def counterexample(plan: dict) -> str:
    return TRACE + claimed(plan, ".violation trace failure", f"violationC {states_of(plan)} kernel_rfl%"
                           if plan["constrained"] or plan["steps"]
                           else "violationC_of_violation (violation bound kernel_rfl%)")


def edge(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A trace whose last step breaks a step property. Nothing admits its last state, so no other route
    and no other statement fits."""
    return {"Verify": (set(), """def trace : List V := edgeTrace% "edge.json"
def failure : StepFailure := edgeFailure% "edge.json"
""" + bounded(plan, "") + claimed(plan, ".stepViolation trace failure", f"violationS {step_bound(plan)} kernel_rfl%"))}


def failed_map(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A trace that ends where a request of `refines` fails. Again no other statement fits."""
    return {"Verify": (set(), """def trace : List V := mapTrace% "map.json"
def failure : RefineFailure := mapFailure% "map.json"
""" + bounded(plan, "") + (claimed(plan, ".violation trace failure", "unsafeF fair_bound kernel_rfl%") if plan["fair"]
                           else claimed(plan, ".violation trace failure", "unsafeB behavior_bound kernel_rfl%")
                           if plan["behavior"] else claimed(plan, FAILED_MAP + "failure", "violationR bound kernel_rfl%")))}


def view_proofs(plan: dict) -> tuple[str, str, str]:
    """Supply the model and (for a failed clause) goal view premises of the behavior claim."""
    if not plan.get("viewClosure"):
        return "", "(seesB_plain kernel_rfl%)", "(goalSeesB_plain kernel_rfl%)"
    path = "clause.json" if plan["route"] == "clause" else "lasso.json"
    closure = f"""def viewed : Tree := tree% "{path}"
theorem viewStarts : behaving.program.starts.all viewed.has = true := kernel_rfl%
theorem viewClosed : Clean behaving.program viewed viewed :=
  (kernel_rfl% : clean behaving.program viewed viewed = true)
"""
    return (closure, "(seesB viewStarts viewClosed kernel_rfl%)",
            "(goalSeesB viewStarts viewClosed kernel_rfl%)")


def failed_property(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A fair behavior that ends in a loop and breaks a property."""
    closure, sees, _ = view_proofs(plan)
    proof = f"violationB behavior_bound {sees} kernel_rfl%" if plan["behavior"] else "violationT judged_bound kernel_rfl%"
    return {"Verify": (set(), "def looping : Loop V := failingOn%\n" + bounded(plan, "") + closure +
                       claimed(plan, ".refuted failingAt% looping", proof))}


def missed(plan: dict) -> dict[str, tuple[set[str], str]]:
    """The same for a property of the past or a deadline, with the place where it fails."""
    return {"Verify": (set(), "def looping : Loop V := missedOn%\ndef place : Miss := missedBy%\n" + bounded(plan, "") +
                       claimed(plan, ".refuted missedAt% looping", "violationP (x := place) past_bound kernel_rfl%"))}


def left(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A trace that ends where a property of a model with constraints fails, at a state or on its last step. The constraints
    may exclude that state, so again no other statement fits."""
    return {"Verify": (set(), "def leaving : List V := exitOn%\n" + bounded(plan, "") + claimed(
        plan, ".broken exitAt% leaving", "violationQ confined_bound kernel_rfl%"))}


def rounded(plan: dict) -> dict[str, tuple[set[str], str]]:
    """The same for a property that fails on a fair behavior within the constraints."""
    return {"Verify": (set(), "def looping : Loop V := roundOn%\n" + bounded(plan, "") + claimed(
        plan, ".refuted roundAt% looping", "lassoQ confined_bound kernel_rfl%"))}


def failed_clause(plan: dict) -> dict[str, tuple[set[str], str]]:
    """The same for a clause of the fairness that a request asks for."""
    closure, sees, goal = view_proofs(plan)
    if plan["behavior"]:
        claim = claimed(plan, ".broken clauseAt% clausePlace% looping",
                        f"brokenB behavior_bound {sees} {goal} kernel_rfl%")
    else:
        claim = claimed(plan, ".refuted clauseAt% clausePlace% looping", "violationF fair_bound kernel_rfl%")
    return {"Verify": (set(), "def looping : Loop V := clauseOn%\n" + bounded(plan, "") + closure + claim)}


# A claim that covers the symmetry of the model. The kernel closes the representatives under every renaming, or replays
# the trace as it is, and shows that every renaming of it fails too.
ORBIT = """def symmetry : Grouping := symmetryOf%
def size : Nat := atomsOf%
def shape : Shape := shapeOf%
def orbited : OrbitContext := ⟨⟨program, []⟩, symmetry, size, shape⟩
theorem bound : BoundO subject model scope orbited := ⟨kernel_rfl%, kernel_rfl%⟩
theorem verified : OrbitStatementV11.Claim subject model scope% symmetryOf% (pendingOf subject model) ({outcome}) :=
  OrbitStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
"""
ORBIT_SAFE = """theorem closed : closedO atomsOf% program shapeOf% (reps% "orbit.json") (starts% "orbit.json")
    (count% "orbit.json") = true := kernel_rfl%
"""


def orbits(plan: dict) -> dict[str, tuple[set[str], str]]:
    """The claim that covers a symmetry."""
    if plan["safe"]:
        return {"Verify": (set(), ORBIT_SAFE + ORBIT.format(outcome='.safe (count% "orbit.json")',
                                                              proof="safeO bound closed"))}
    outcome = '.violation (lifted% "orbit.json") (orbitfailure% "orbit.json")'
    return {"Verify": (set(), 'def hops : List Hop := hops% "orbit.json"\n' + ORBIT.format(
        outcome=outcome, proof="violationO bound (hs := hops) kernel_rfl% kernel_rfl% kernel_rfl%"))}


def assumptions(plan: dict) -> tuple[list[int], str]:
    """The boundaries of similarly costly leaf ranges and the join of all that the outcome needs."""
    cuts, spent = [0], 0
    for i, micros in enumerate(plan["micros"]):
        if spent and spent + micros > LEAF_MICROS:
            cuts.append(i)
            spent = 0
        spent += micros
    cuts.append(len(plan["micros"]))
    count, kind = plan["answers"], plan["outcome"]
    text = "".join(f"theorem answer{i} : comesTo% {i} := answered% {i}\n" for i in range(count))
    # Those before the last are true, whatever the outcome.
    before = "AssumeContext.BeforeU.none"
    for i in range(count if kind == "checked" else count - 1):
        before = f"({before}.next (AssumeContext.atU_of rfl answer{i} rfl))"
    result = (f"checkedU same rfl {before}" if kind == "checked" else
              f"{'failsU' if kind == 'false' else 'faultsU'} same {before} (AssumeContext.atU_of rfl answer{count - 1} rfl)")
    return cuts, f"""{text}theorem result : AssumeU subject model assumeOutcome% := {result}
theorem verified : AssumeStatementV11.Claim subject model assumptions% uncovered% assumeOutcome% :=
  AssumeStatementV11.claimU same kernel_rfl% result
"""


Piece = TypeVar("Piece")


def prove(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> None:
    """Compile Verify. The plan only decides how to divide the kernel's work."""
    def emit(name: str, text: str) -> None:
        inputs[name + ".lean"] = text.encode()
        (job / (name + ".lean")).write_bytes(inputs[name + ".lean"])

    plan = json.loads((job / "plan.json").read_bytes())
    wrap = lambda body: f"{HEAD}{body}end Job\n"  # noqa: E731
    if plan["route"] == "assumptions":
        emit("Subject", (HERE / "AssumeSubject.lean").read_text())
        compile_module(lean, lib, job, "Subject")
        cuts, join = assumptions(plan)
        # Each leaves% reads the whole plan and checks a separate kernel
        # declaration per leaf. Share the import and plan across adjacent
        # ranges, retaining at least one group per worker on larger plans.
        count = len(cuts) - 1
        width = min(4, max(1, count // HEAVY))
        batches = {f"Leaf{i}": range(i, min(i + width, count)) for i in range(0, count, width)}
        imports: set[str] = set()
        lock = threading.Lock()

        def leaves(group: range) -> None:
            name = f"Leaf{group.start}"
            with lock:
                emit(name, "import Subject\n" + wrap(f"leaves% {cuts[group.start]} {cuts[group.stop]}\n"))
                imports.add(name)
            compile_module(lean, lib, job, name)

        def batch(name: str) -> None:
            group = batches[name]
            try:
                leaves(group)
            except (subprocess.TimeoutExpired, Refusal) as error:
                if len(group) == 1 or (isinstance(error, Refusal) and str(error) != "resource limit"):
                    raise
                # The first original range replaces the failed batch under the same name.
                for i in group:
                    leaves(range(i, i + 1))

        schedule({name: set() for name in batches}, batch, HEAVY)
        emit("Verify", "".join(f"import {name}\n" for name in sorted(imports)) + wrap(join))
        compile_module(lean, lib, job, "Verify")
        return
    subject = (HERE / "Subject.lean").read_text()
    if plan.get("responsePieces"):
        subject = "import V11ConfinedFast\n" + subject
    if plan.get("keeping"):
        subject = "import FairPieces\n" + subject
    if plan["composed"]:
        if subject.count(SUBJECT) != 1:
            raise Refusal("subject template")
        subject = subject.replace(SUBJECT, IMPORTED if plan["imported"] or plan["behavior"] else COMPOSED)
    whole = "def context : Context := contextOf%\n"
    if subject.count(whole) != 1:
        raise Refusal("subject template")
    if plan["steps"] and "key.json" not in inputs:
        subject = subject.replace(whole, whole + STEPPED + (MAPPED if plan["maps"] else "") +
                                  (BEHAVING if plan["behavior"] else "") +
                                  (JUDGING if plan["temporal"] or plan["past"] or plan["branching"] or plan["chances"]
                                   or (plan["fair"] and plan["safe"]) else "") +
                                  (RECALLING if plan["past"] or plan["branching"] or plan["chances"] else "") +
                                  (FORKING if plan["branching"] or plan["chances"] else "") +
                                  (CHANCING if plan["chances"] else "") +
                                  (CONFINING if plan["confined"] else "") +
                                  (FAIRLY if plan["fair"] else "") +
                                  (ENTIRE if plan["safe"] and (plan["fair"] or plan["behavior"]) else ""))
    split_start = plan.get("starts") and not plan["safe"] and not plan["steps"] and not plan["constrained"]
    if plan["route"] != "whole" or split_start:
        opened, workers = "", SMALL
        part_claims: dict[str, list[SymbolicClaim]] = {}
        slot_batches: dict[str, list[str]] = {}
        quarters: dict[str, str] = {}
        if plan["route"] == "symbolic" and "key.json" in inputs:
            subject = "import KeyCycles\n" + subject.replace(whole, "")
            evidence = json.loads(inputs["key.json"])["proof"]
            if evidence == "cycle":
                proof = "F0.V11.Sym.Cycles.automatic_safe (g := subject) (model := model) (scope := scope) kernel_rfl%"
            elif type(evidence) is int and evidence >= 0:
                proof = f"F0.V11.Sym.Keys.source_safe (g := subject) (model := model) (cert := ⟨{evidence}⟩) kernel_rfl%"
            else:
                raise Refusal("invalid key evidence")
            modules = {"Subject": (set(), ""), "Verify": ({"Subject"}, claimed(plan, ".safe", proof))}
            workers = HEAVY
        elif split_start:
            subject = subject.replace("import Report", "import SymReport")
            subject = subject.replace(whole, "def context : Context := stubOf%\n")
            modules = initial_failure(plan)
            opened, workers = "open F0.V11.Loads\n", HEAVY
        elif plan["route"] == "symbolic":
            cert = json.loads((job / "sym.json").read_bytes())
            rank = json.loads((job / "rank.json").read_bytes()) if plan["ranking"] else None
            modules, part_claims = symbolic(plan, cert, rank)
            subject = (HERE / "SymSubject.lean").read_text()
            if subject.count(SYM_HINT) != 1:
                raise Refusal("subject template")
            hint = SYM_RANKED if plan["ranking"] else SYM_STEPPED if "edges" in cert else SYM_HINT
            if plan["past"]:
                hint += """
def pastJobs : List JudgedP := (timely subject model).toOption.getD []
def histories : List PastInduct.Proof := sym% "sym.json" "proofs"
"""
            elif plan["maps"]:
                hint += SYM_MAPPED + "".join(SYM_REQUEST.format(i=i) for i in range(len(cert["mapParts"])))
            # Lean reads the files itself. Release the decoded trees before starting any compiler processes.
            del cert, rank
            subject = subject.replace(SYM_HINT, hint)
            # Batched symbolic modules retain more Lean heap across theorems than single-piece modules,
            # so halve concurrency to stay well below the process-group memory limit.
            opened, workers = "open F0.V11.Sym F0.V11.Loads\n", max(1, HEAVY // 2)
        else:
            modules = (slices(plan, slot_batches, quarters) if plan["route"].startswith("slots") else
                       edge(plan) if plan["route"] == "edge" else
                       failed_map(plan) if plan["route"] == "map" else
                       failed_property(plan) if plan["route"] == "lasso" else
                       missed(plan) if plan["route"] == "miss" else
                       left(plan) if plan["route"] == "exit" else
                       rounded(plan) if plan["route"] == "round" else
                       failed_clause(plan) if plan["route"] == "clause" else
                       orbits(plan) if plan["route"] == "orbit" else spans(plan))
            # `V11Slice`, `V11StepFast` and `V11RefineFast` write their terms about constants of these names. No constraints
            # and no judged steps, no context.
            named = ("def _root_.context : Context := contextOf%\n" if plan["constrained"] else
                     "def _root_.program : Program := programOf%\n")
            if (plan["steps"] or plan.get("continuation")) and not plan["constrained"]:
                named += "def context : Context := ⟨program, []⟩\n"
            subject = subject.replace(whole, named).replace("def stepped", "def _root_.stepped")
            subject = subject.replace("def mapped", "def _root_.mapped")
            if plan.get("loads"):
                subject = subject.replace("import Report", "import SymReport")
        # A property join can also import batches. Render each such consumer
        # only after the scheduler knows which child modules succeeded.
        batches = part_claims.keys() | slot_batches.keys()
        pending = batches | quarters.keys()
        deferred = quarters.keys() | {name for name, (needs, _) in modules.items() if not needs.isdisjoint(pending)}

        def imports(needs: set[str]) -> str:
            return "".join(f"import {need}\n" for need in sorted(needs) if not need.startswith("Slots"))

        for name, (needs, body) in modules.items():
            if name.startswith("Slots"):
                emit(name, "import Select\n" + body)
                continue
            if name in deferred:
                continue
            # The first module holds the inputs. The others import what they need of the rest.
            emit(name, (imports(needs) or subject) + wrap(opened + body))
        budgeted = plan["route"] == "symbolic"
        proposed = budgeted and (proposing(inputs) or plan["past"])
        spent = costs(job)["proposal"]["cpu_s"] if budgeted else 0.0
        spent_lock = threading.Lock()
        resolved_parts: dict[str, list[str]] = {}

        def charge(seconds: float) -> None:
            # Each worker adds only its own measurement, including failed batches and retries.
            nonlocal spent
            with spent_lock:
                spent += seconds

        def check_budget(name: str, claims: list[SymbolicClaim] | None = None) -> None:
            if budgeted:
                with spent_lock:
                    over = spent > (PROOF_SECONDS if proposed else ATTEMPT_SECONDS)
                if over:
                    error = Refusal(PROPOSAL_OVERSPENT if proposed else OVERSPENT)
                    error.replay_part = name, claims or []
                    raise error

        def compile_checked(name: str) -> None:
            check_budget(name)
            compile_module(lean, lib, job, name, charge=charge if budgeted else None)

        def compile_part(name: str, claims: list[Piece], render: Callable[[list[Piece]], str],
                         head: str, suffixes: str) -> list[str]:
            try:
                compile_checked(name)
                return [name]
            except (subprocess.TimeoutExpired, Refusal) as error:
                if len(claims) <= 1 or (isinstance(error, Refusal) and str(error) != "resource limit"):
                    # Preserve the original exception for retry decisions. Only the final message uses the batch.
                    error.replay_part = name, claims
                    raise
                mid = len(claims) // 2
                halves = [(name + suffixes[0], claims[:mid]), (name + suffixes[1], claims[mid:])]
                with spent_lock:
                    inputs.pop(name + ".lean", None)
                (job / (name + ".lean")).unlink(missing_ok=True)
                made: list[str] = []
                for sub_name, sub_claims in halves:
                    check_budget(sub_name, sub_claims)
                    with spent_lock:
                        emit(sub_name, head + wrap(opened + render(sub_claims)))
                    made.extend(compile_part(sub_name, sub_claims, render, head, suffixes))
                return made

        def compiled(name: str) -> None:
            needs, body = modules[name]
            if name in quarters:
                # Only an excluded transition (slot zero) needs action blocks.
                # The join still checks every row, including the separator.
                slots = json.loads((job / quarters[name]).read_bytes())
                if 0 not in (slots["after"] or []) and all(0 not in row for row in slots["slots"]):
                    with spent_lock:
                        resolved_parts[name] = []
                    return
            if name in batches:
                head = imports(needs)
                # Property modules name a subtree. Its halves are its children.
                parts = (compile_part(name, part_claims[name], render_claims, head, "ab") if name in part_claims else
                         compile_part(name, slot_batches[name], "".join, head, "01" if "At" in name else "ab"))
                with spent_lock:
                    resolved_parts[name] = parts
                return
            if name in deferred:
                with spent_lock:
                    final_needs = {dep for need in needs for dep in resolved_parts.get(need, [need])}
                    emit(name, imports(final_needs) + wrap(opened + body))
            compile_checked(name)

        return schedule({name: needs for name, (needs, _) in modules.items()}, compiled, workers)
    if plan["behavior"] and plan["holding"]:
        suffix_keys = set(plan["suffixKeys"])
        plan["suffixes"] = [i for i, key in enumerate(plan["holding"]) if key in suffix_keys]
        plan["loopRows"] = loop_rows(plan)
    data, parts, join = closure(plan) if plan["safe"] else ("", {}, counterexample(plan))
    data = bounded(plan, BOUND[False]) + data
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


def proposing(inputs: dict[str, bytes]) -> bool:
    """Whether this job is for a proposal of the proposer."""
    said = json.loads(inputs["engine.json"])
    return isinstance(said, dict) and "induction" in said


def inducing(inputs: dict[str, bytes]) -> bool:
    """Whether this job may end with a proof by induction: one for a proposal, or one for a model with more states than a
    replay may hold. Only then may a claim list no state."""
    said = json.loads(inputs["engine.json"])
    return isinstance(said, dict) and ("induction" in said or "large" in said)


def assumed(packet: dict, inputs: dict[str, bytes], scope: dict) -> dict:
    """The result for a model without states. It is about no state, so it has no scope and is never full."""
    if packet["semantics"] != "v1.1":
        raise Refusal("unknown semantics")
    if packet["model"] != inputs["model"].decode() or scope != dict(omitted=packet["omitted"], constraints=[], pending=[]):
        raise Refusal("selection drift")
    if packet["omitted"] and inputs["consent"] != b"yes":
        raise Refusal("projection consent required")
    result = dict(receipt=packet["receipt"], semantics=packet["semantics"], assumptions=packet["assumptions"],
                  omitted=packet["omitted"])
    if packet["outcome"] == "checked":
        return dict(result, status="assumptions-checked")
    return dict(result, status="assumptions-refuted", failure=packet["outcome"])


def pinned(module: str, manifest: str, *, seal: bool = False) -> None:
    """Walk the imports independently of both lists in the manifest. Only SOURCES supplies paths to open.
    P0 files outside the closure are checked by v11/p1.py against the build, as before."""
    path = STATEMENTS / manifest
    try:
        if path.is_symlink() or not path.is_file():
            raise Refusal("missing statement pins")
        if manifest == FAIR_DEADLINE[1]:
            listed = due_json(path.read_bytes())
            exact_keys(listed, "statement status modules inputs seal")
            if seal:
                listed = listed["seal"]
                exact_keys(listed, "statement status modules inputs")
        else:
            listed = json.loads(path.read_bytes())
        if listed["statement"] != module or listed["status"] != "unsigned, inactive":
            raise Refusal("wrong statement pins")
        modules, inputs = listed["modules"], listed["inputs"]
        seen, files = set(), set()
        todo = [module]
        while todo:
            name = todo.pop()
            if name in seen:
                continue
            source = SOURCES[name]
            key = str(source.resolve().relative_to(HERE.parents[4]))
            group = modules[name.replace("/", ".")]
            if group not in ("new", "reused-P0") or source.is_symlink() or not source.is_file():
                raise Refusal("invalid statement closure")
            data = source.read_bytes()
            if inputs[key] != {"group": group, "sha256": sha256(data).hexdigest()}:
                raise Refusal("stale statement pins")
            seen.add(name)
            files.add(key)
            # The statement closures import only repository modules. An unknown dependency must fail closed.
            todo.extend(dep.replace(".", "/") for dep in header_imports(data.decode()))
        if (set(modules) != {name.replace("/", ".") for name in seen}
                or files != {key for key, entry in inputs.items() if entry["group"] != "P0"}):
            raise Refusal("invalid statement closure")
    except (CacheError, KeyError, OSError, TypeError, ValueError) as error:
        raise Refusal("invalid statement closure") from error


def attested(receipt: dict, inputs: dict[str, bytes], omissions: list | None = None,
             inductive: dict | None = None, hidden: dict | None = None,
             continuation: list | None = None) -> None:
    """Bind the receipt to this request and the pinned sources of its claim and wrappers."""
    if receipt["request"] != inputs["request"].decode():
        raise Refusal("stale receipt")
    claim = receipt.get("statement")
    if not isinstance(claim, str) or claim not in MANIFESTS:
        raise Refusal("a statement without a review entry")
    pinned(claim.partition(".")[0], MANIFESTS[claim])
    if omissions:
        pinned(*OMISSION)
    if inductive is not None:
        if "original.json" not in inputs:
            raise Refusal("missing original graph")
        pinned(*INDUCTIVE)
    elif "original.json" in inputs and inputs["graph.json"] != inputs["original.json"]:
        raise Refusal("expanded graph without a claim")
    if hidden is not None:
        pinned(*HIDDEN)
    if continuation is not None:
        pinned(*CONTINUATION)


def retain_audit(job: Path, inputs: dict[str, bytes], result: dict) -> Path:
    """Keep the audited module inside the supervised run until Rust settles the raw reply."""
    if MARKER is not None and sys.argv[1:] == ["--keep-audit"]:
        try:
            target = MARKER.parent / digest_of(result)
            (job / "inputs.json").write_text(json.dumps({k: sha256(v).hexdigest() for k, v in inputs.items()}))
            job.rename(target)
            return target
        except OSError:
            pass  # The ordinary receipt is still valid.
    return job


def test_grade(request: bytes) -> dict | None:
    """Import only the final raw theorem in this run. There is no proposal or retry here."""
    if MARKER is None:
        return None
    job = MARKER.parent / "settled"
    hashes = json.loads((job / "inputs.json").read_bytes())
    inputs = {name: (job / name).read_bytes() for name in hashes}
    if request != inputs["request"] or any(sha256(data).hexdigest() != hashes[k] for k, data in inputs.items()):
        raise Refusal("changed audit inputs")
    lean = compiler()
    lib = library(lean)
    pinned(*GRADE)
    (job / "Grade.lean").write_text(
        "import Audit\nimport GradeRelease\nset_option maxRecDepth 65536\n"
        "set_option maxHeartbeats 24000000\ngrade% Job.verified\n")
    compile_module(lean, lib, job, "Grade")
    if not (job / "grade.json").exists():
        return None
    proof = json.loads((job / "grade.json").read_bytes())
    if (proof["request"] != inputs["request"].decode() or proof["statement"] != "GradeStatementV11.Claim"
            or any((job / name).read_bytes() != data for name, data in inputs.items())
            or (job / "packet.json").read_bytes() != (job / "audited.json").read_bytes()):
        raise Refusal("grade drift")
    return proof


FAIR_DEADLINE = ("FairDeadlineOrigin", "p1_fair_deadline.json")
DUE_PHASES = ("FairDuePropose", "FairDueReview", "FairDueConfirm")


def due_json(raw: bytes):
    def unique(pairs: list) -> dict:
        result = {}
        for key, value in pairs:
            if key in result:
                raise Refusal("duplicate deadline field")
            result[key] = value
        return result

    def invalid(token: str):
        raise Refusal("invalid deadline number")

    return json.loads(raw.decode("utf-8"), object_pairs_hook=unique, parse_constant=invalid, parse_float=invalid)


def exact_keys(value: object, keys: str) -> None:
    if not isinstance(value, dict) or value.keys() != set(keys.split()):
        raise Refusal("invalid deadline request")


def due_nat(value: object) -> bool:
    return type(value) is int and 0 <= value < 2**64


def same_json(left: object, right: object) -> bool:
    # In Python ordinary equality would identify true with 1.
    return json.dumps(left, sort_keys=True) == json.dumps(right, sort_keys=True)


def deadline_inputs(raw: bytes) -> tuple[dict, dict[str, bytes]]:
    r = due_json(raw)
    exact_keys(r, "parameters graph exit ordinary states")
    p, g, engine, states = r["parameters"], r["graph"], r["ordinary"], r["states"]
    exact_keys(p, "file sha256 model name property bound entry strengths limit cap work")
    exact_keys(p["property"], "position index")
    exact_keys(g, "entry root files models lowered")
    exact_keys(engine, "file model outcome")
    if (any(not isinstance(p[k], str) or not p[k] for k in ("file", "sha256", "model", "name"))
            or not re.fullmatch("[0-9a-f]{64}", p["sha256"])
            or any(not due_nat(p[k]) or not p[k] for k in ("limit", "cap", "work"))
            or (p["cap"], p["work"]) != (1_000_000, 8_000_000)
            or not due_nat(p["bound"]) or p["bound"] >= 2**32
            or not isinstance(p["entry"], list) or len(p["entry"]) != 2
            or not all(due_nat(n) for n in p["entry"]) or p["entry"][0] >= p["entry"][1]
            or not all(due_nat(n) for n in p["property"].values()) or p["property"]["index"] != 0
            or not isinstance(p["strengths"], list) or not p["strengths"]
            or not all(type(x) is bool for x in p["strengths"])
            or not isinstance(g["files"], list) or len(g["files"]) != 1
            or not isinstance(g["models"], list) or g["models"].count(p["model"]) != 1
            or g["lowered"] != {p["model"]: None} or g["entry"] != p["file"]
            or engine["file"] != p["file"] or engine["model"] != p["model"]
            or not due_nat(r["exit"]) or r["exit"] not in (0, 1) or not isinstance(states, list)):
        raise Refusal("invalid deadline parameters")
    exact_keys(g["files"][0], "path module ast")
    if g["files"][0]["path"] != p["file"]:
        raise Refusal("deadline file drift")
    choice = {k: p[k] for k in ("model", "limit", "cap", "work")}
    choice.update(p["property"], exit=r["exit"], trace=[{"state": v} for v in states])
    out = engine["outcome"]
    if r["exit"] == 0:
        if out != {"kind": "ok"} or states:
            raise Refusal("deadline success drift")
    else:
        exact_keys(out, "kind name witness")
        w = out["witness"]
        exact_keys(w, "property history ending back_to t far")
        if (out["kind"] != "property" or out["name"] != p["name"]
                or not same_json(w["property"], p["property"])
                or w["ending"] != "Prefix" or w["back_to"] is not None
                or not due_nat(w["t"]) or not due_nat(w["far"])
                or not isinstance(w["history"], list) or len(w["history"]) != len(states)
                or w["t"] + w["far"] + 1 != len(states) or len(states) > p["cap"]):
            raise Refusal("deadline prefix drift")
        for i, (step, state) in enumerate(zip(w["history"], states)):
            exact_keys(step, "action args fields")
            if (not isinstance(state, dict) or not isinstance(step["fields"], list)
                    or len(step["fields"]) != len(state) or not isinstance(step["args"], list)
                    or step["action"] is not None and not due_nat(step["action"])
                    or i == 0 and (step["action"] is not None or step["args"])):
                raise Refusal("invalid deadline state")
        choice.update(t=w["t"], far=w["far"])
    digest = sha256(raw).hexdigest()
    if digest != os.environ.get("SPOCK_DEADLINE_SHA256"):
        raise Refusal("changed deadline request")
    return r, {"input.json": raw, "request": digest.encode(),
               "graph.json": json.dumps(g, ensure_ascii=False).encode(),
               "selection.json": json.dumps(choice, ensure_ascii=False).encode()}


def deadline_receipt(audit: dict, request: dict, digest: str, evidence: str) -> None:
    exact_keys(audit, "model request evidence status statement duties miss")
    p, states = request["parameters"], request["states"]
    d = audit["duties"]
    exact_keys(d, "name property entry bound predicates written instances invariants steps refinements")
    if (audit["evidence"] != evidence or audit["statement"] != "FairDeadlineStatementV11.Claim" or audit["request"] != digest
            or audit["model"] != p["model"] or audit["status"] != ("refuted" if states else "verified-full")
            or any(not same_json(d[k], p[k]) for k in ("name", "property", "entry", "bound"))
            or not isinstance(d["predicates"], list) or len(d["predicates"]) != 2
            or not all(due_nat(n) for n in d["predicates"]) or d["predicates"][0] == d["predicates"][1]
            or not isinstance(d["written"], list) or len(d["written"]) != len(p["strengths"])
            or not isinstance(d["instances"], list)):
        raise Refusal("stale deadline receipt")
    cursor = 0
    instances = d["instances"]
    for index, strong in enumerate(p["strengths"]):
        place = d["written"][index]
        exact_keys(place, "position index")
        if (not all(due_nat(n) for n in place.values()) or place["index"] != index
                or place["position"] != d["written"][0]["position"]):
            raise Refusal("deadline clause drift")
        start = cursor
        while cursor < len(instances) and same_json(instances[cursor]["clause"], place):
            item = instances[cursor]
            exact_keys(item, "clause strong names values")
            if (item["strong"] is not strong or not isinstance(item["names"], list)
                    or not isinstance(item["values"], list) or len(item["names"]) != len(item["values"])):
                raise Refusal("deadline instance drift")
            cursor += 1
        if start == cursor:
            raise Refusal("missing deadline instance")
    if cursor != len(instances):
        raise Refusal("extra deadline instances")
    miss = audit["miss"]
    if not states:
        if miss is not None:
            raise Refusal("unexpected deadline miss")
        return
    exact_keys(miss, "t far prefix lasso")
    loop, w = miss["lasso"], request["ordinary"]["outcome"]["witness"]
    exact_keys(loop, "back states")
    back = loop["back"]
    if (any(not due_nat(miss[k]) or miss[k] != w[k] for k in ("t", "far"))
            or not same_json(miss["prefix"], states) or not isinstance(loop["states"], list)
            or not same_json(loop["states"][:len(states)], states)
            or back is not None and (not due_nat(back) or back >= len(loop["states"]) - 1)):
        raise Refusal("deadline cut or lasso drift")


def fair_deadline(raw: bytes) -> bytes:
    if MARKER is None:
        raise Refusal("deadline requires a supervised run")
    request, inputs = deadline_inputs(raw)
    job = MARKER.parent / "fair-deadline"
    job.mkdir(mode=0o700)
    output = job / "audited.json"
    sources = {f"{name}.lean": (HERE / f"{name}.lean").read_bytes() for name in DUE_PHASES}
    inputs.update(sources)
    for name, data in inputs.items():
        (job / name).write_bytes(data)

    expected = set(inputs)

    def unchanged() -> None:
        if ({f.name for f in job.iterdir()} != expected
                or any(not f.is_file() or f.is_symlink() for f in job.iterdir())):
            raise Refusal("missing or extra deadline evidence")
        if (any((job / k).is_symlink() or (job / k).read_bytes() != v for k, v in inputs.items())
                or any((HERE / k).read_bytes() != v for k, v in sources.items())):
            raise Refusal("deadline input or evidence changed")

    def pins() -> None:
        pinned(*FAIR_DEADLINE)
        pinned("FairDueSeal", FAIR_DEADLINE[1], seal=True)

    pins()
    lean = compiler()
    lib = library(lean)
    for module in DUE_PHASES:
        unchanged()
        if output.exists() or output.is_symlink():
            raise Refusal("premature deadline audit")
        compile_module(lean, lib, job, module)
        expected.update({"costs.jsonl", module + ".log", module + ".olean"})
        if module == "FairDuePropose":
            for name in ("due.json", "history.json"):
                data = (job / name).read_bytes()
                due_json(data)
                inputs[name] = data
            proof = due_json(inputs["due.json"])
            exact_keys(proof, "states loop" if request["exit"] else "states ways ranks")
            if not isinstance(proof["states"], list) or not 0 < len(proof["states"]) <= request["parameters"]["limit"]:
                raise Refusal("deadline state limit")
            inputs["evidence"] = sha256(inputs["due.json"]).hexdigest().encode()
            (job / "evidence").write_bytes(inputs["evidence"])
            expected.update(inputs)
            expected.remove("FairDuePropose.olean")
            # The proof cannot resolve a proposal module, even accidentally.
            (job / "FairDuePropose.olean").unlink()
        elif module == "FairDueReview":
            inputs["FairDueReview.olean"] = (job / "FairDueReview.olean").read_bytes()
        else:
            expected.add("audited.json")
    unchanged()
    pins()
    if not output.is_file() or output.is_symlink():
        raise Refusal("missing deadline audit")
    data = output.read_bytes()
    digest = inputs["request"].decode()
    audit = due_json(data)
    deadline_receipt(audit, request, digest, inputs["evidence"].decode())
    logged(lambda: dict(model=audit["model"], request=digest, route="fair-deadline",
                        status=audit["status"], reason="-", statement=audit["statement"], **costs(job)))
    return data


FAIR_PAST = ("FairPastStatementV11", "p1_fair_past.json")


def fair_past_inputs(raw: bytes) -> tuple[dict, dict[str, bytes]]:
    """Only the joint opt-in submits an ordinary decision. Never accept a supplied proof."""
    r = json.loads(raw)
    if (not isinstance(r, dict) or r.keys() != {"model", "graph", "limit", "engine", "strengths", "name"}
            or type(r["limit"]) is not int or r["limit"] < 1
            or not isinstance(r["model"], str) or not r["model"]
            or not isinstance(r["name"], str) or not r["name"]
            or not isinstance(r["strengths"], list) or not r["strengths"]
            or not all(type(s) is bool for s in r["strengths"])
            or not isinstance(r["graph"], dict) or r["graph"]["lowered"] != {}):
        raise Refusal("invalid fair past request")
    e = r["engine"]
    if (not isinstance(e, dict) or type(e["version"]) is not int or e["version"] != 1
            or e["spec"] != r["graph"]["entry"] or e["model"] != r["model"]
            or e["unchecked"] != [] or not isinstance(e["trace"], list)
            or any(e.get(k) is not None for k in ("back_to", "back_step", "trace_kind"))):
        raise Refusal("expected an ordinary closed check or prefix")
    trace = e["trace"]
    if (e["outcome"]["kind"] != ("property" if trace else "ok")
            or trace and e["outcome"]["name"] != r["name"]):
        raise Refusal("fair past property drift")
    for i, step in enumerate(trace):
        if (not isinstance(step, dict) or step.keys() != {"action", "args", "state"}
                or not isinstance(step["state"], dict) or not isinstance(step["args"], list)
                or step["action"] is not None and not isinstance(step["action"], str)
                or (i == 0 or step["state"] == trace[i-1]["state"])
                and (step["action"] is not None or step["args"])):
            raise Refusal("invalid prefix step")
    decision = "FairPastFails" if trace else "FairPastHolds"
    sources = ("FairPastPropose", "FairPastReview", "FairPastConfirm")
    return r, {
        "request": sha256(raw).hexdigest().encode(),
        "model": r["model"].encode(),
        "limit": str(r["limit"]).encode(),
        "graph.json": json.dumps(r["graph"], ensure_ascii=False).encode(),
        "engine.json": json.dumps(e, ensure_ascii=False).encode(),
        "FairPastDecision.lean": (HERE / f"{decision}.lean").read_bytes(),
        **{f"{m}.lean": (HERE / f"{m}.lean").read_bytes() for m in sources},
    }


def fair_past_receipt(audit: dict, request: dict, digest: str) -> None:
    """The ordinary report ends at the cut. Only the audited proof can supply its extension."""
    trace = [s["state"] for s in request["engine"]["trace"]]
    fields = {"model", "request", "status", "statement", "duties"}
    if trace:
        fields.update(("prefix", "at", "lasso"))
    if (not isinstance(audit, dict) or audit.keys() != fields or audit["request"] != digest
            or audit["model"] != request["model"] or audit["statement"] != "FairPastStatementV11.Claim"
            or audit["status"] != ("refuted" if trace else "verified-full")):
        raise Refusal("stale fair past receipt")
    d = audit["duties"]
    if (d["name"] != request["name"] or type(d["property"]["index"]) is not int
            or d["property"]["index"] != 0 or not d["written"]
            or len(d["written"]) != len(request["strengths"])):
        raise Refusal("fair past duty drift")
    # Strengths count written clauses. Only the audited Lean expansion supplies
    # the ordered binder values and the size of each nonempty group.
    position = d["written"][0]["position"]
    instances = d["instances"]
    cursor = 0
    for index, (place, strong) in enumerate(zip(d["written"], request["strengths"])):
        if (type(place["position"]) is not int or type(place["index"]) is not int
                or place != {"position": position, "index": index}):
            raise Refusal("fair past clause drift")
        start = cursor
        while cursor < len(instances) and instances[cursor]["clause"] == place:
            item = instances[cursor]
            if (type(item["clause"]["index"]) is not int or type(item["clause"]["position"]) is not int
                    or item["strong"] is not strong or len(item["names"]) != len(item["values"])):
                raise Refusal("fair past instance drift")
            cursor += 1
        if cursor == start:
            raise Refusal("missing fair past instances")
    if cursor != len(instances):
        raise Refusal("unexpected fair past instances")
    if trace:
        def canonical(states: object) -> str:
            return json.dumps(states, sort_keys=True, allow_nan=False)

        loop = audit["lasso"]
        back = loop["back"]
        if (type(audit["at"]) is not int or audit["at"] != len(trace) - 1
                or canonical(audit["prefix"]) != canonical(trace)
                or not isinstance(loop["states"], list)
                or canonical(loop["states"][:len(trace)]) != canonical(trace)
                or back is not None and (type(back) is not int or not 0 <= back < len(loop["states"]) - 1)):
            raise Refusal("fair past prefix drift")


def fair_past(raw: bytes) -> bytes:
    if MARKER is None:
        raise Refusal("fair past requires a supervised run")
    request, inputs = fair_past_inputs(raw)
    job = MARKER.parent / "fair-past"
    job.mkdir(mode=0o700)
    for name, data in inputs.items():
        (job / name).write_bytes(data)
    lean = compiler()
    lib = library(lean)
    pinned(*FAIR_PAST)
    output = job / "audited.json"
    for module in ("FairPastPropose", "FairPastReview", "FairPastDecision", "FairPastConfirm"):
        if output.exists() or any((job / k).read_bytes() != v for k, v in inputs.items()):
            raise Refusal("fair past input drift")
        compile_module(lean, lib, job, module)
        if module == "FairPastPropose":
            inputs["fair.json"] = (job / "fair.json").read_bytes()
    if any((job / k).read_bytes() != v for k, v in inputs.items()):
        raise Refusal("fair past audit drift")
    data = output.read_bytes()
    digest = inputs["request"].decode()
    audit = json.loads(data)
    fair_past_receipt(audit, request, digest)
    logged(lambda: dict(model=request["model"], request=digest, route="fair-past",
                        status=audit["status"], reason="-", statement=audit["statement"], **costs(job)))
    return data


def initializer_inputs(raw: bytes) -> dict[str, bytes]:
    """No proposal, expanded graph, engine answer or external hint on this route."""
    request = json.loads(raw)
    if (not isinstance(request, dict) or request.keys() != {"model", "graph", "hint", "limit", "consent"}
            or request["consent"] is not True or request["hint"] is not None
            or type(request["limit"]) is not int or request["limit"] <= 0
            or not isinstance(request["model"], str) or not request["model"]
            or not isinstance(request["graph"], dict)):
        raise Refusal("wrong initializer request")
    return {
        "request": sha256(raw).hexdigest().encode(),
        "graph.json": json.dumps(request["graph"], ensure_ascii=False).encode(),
        "model": request["model"].encode(),
        "EmptyInitGrade.lean": (HERE / "EmptyInitGrade.lean").read_bytes(),
        "Grade.lean": (b"import EmptyInitGrade\nimport GradeRelease\nset_option Elab.async false\n"
                       b"set_option maxRecDepth 65536\nset_option maxHeartbeats 24000000\n"
                       b"emptyGrade% Job.initialized\n"),
    }


def initializer_grade(raw: bytes) -> bytes:
    """One supervised job for this request. Never read or create a settled state receipt."""
    if MARKER is None:
        raise Refusal("initializer comparison requires a supervised run")
    inputs = initializer_inputs(raw)
    job = MARKER.parent / "initializer"
    job.mkdir(mode=0o700)  # Refuse any existing job, including an earlier proof for this request.
    for name, content in inputs.items():
        (job / name).write_bytes(content)
    lean = compiler()
    lib = library(lean)
    pinned(*GRADE)
    compile_module(lean, lib, job, "EmptyInitGrade")
    output = job / "grade.json"
    if output.exists() or any((job / k).read_bytes() != data for k, data in inputs.items()):
        raise Refusal("changed initializer inputs")
    compile_module(lean, lib, job, "Grade")
    data = output.read_bytes()
    audit = json.loads(data)
    if (audit["statement"] != "EmptyInitStatementV11.Claim" or audit["model"] != inputs["model"].decode()
            or audit["proof"]["statement"] != "GradeStatementV11.Claim"
            or audit["proof"]["request"] != inputs["request"].decode()
            or any((job / k).read_bytes() != expected for k, expected in inputs.items())):
        raise Refusal("initializer audit drift")
    logged(lambda: dict(model=audit["model"], request=audit["proof"]["request"], route="empty-init",
                        status="graded", reason="-", statement=audit["statement"], **audit["scope"], **costs(job)))
    return data


PROJECTED_CLAIMS = ("RankingStatementV11.Eventually.Certified", "RankingStatementV11.Eventually.Failed")


def projected_receipt(proof: object, digest: str, model: str, selection: dict, scope: dict) -> None:
    """This companion never changes the omissions of the underlying state theorem."""
    positions = ("fairness", "properties", "position", "property_index", "index")
    names = ("model", "property", "eventuality", "rank", "helper")
    if (not isinstance(proof, dict) or set(proof) != {"statement", "request", "selection"}
            or proof["statement"] not in PROJECTED_CLAIMS or proof["request"] != digest
            or not isinstance(digest, str) or not re.fullmatch(r"[0-9a-f]{64}", digest)
            or not isinstance(selection, dict) or set(selection) != {*positions, *names}
            or selection["model"] != model
            or not all(isinstance(selection[k], str) and selection[k] for k in names)
            or not all(type(selection[k]) is int and selection[k] >= 0 for k in positions)
            or json.dumps(proof["selection"], sort_keys=True) != json.dumps(selection, sort_keys=True)):
        raise Refusal("projected ranking drift")
    omitted = [["fairness", selection["fairness"]], ["properties", selection["properties"]],
               ["rankings", selection["position"]]]
    occupied = {i for _, i in omitted}
    if (len(occupied) != 3 or not isinstance(scope, dict)
            or set(scope) != {"omitted", "constraints", "pending"} or scope["pending"] != []
            or not isinstance(scope["constraints"], list)
            or json.dumps(scope["omitted"]) != json.dumps(sorted(omitted, key=lambda item: item[1]))):
        raise Refusal("projected ranking scope drift")
    slots: dict[str, int] = {}
    previous = -1
    for item in scope["constraints"]:
        if (not isinstance(item, list) or len(item) != 2 or item[0] not in ("constraints", "step_constraints")
                or type(item[1]) is not int or item[1] < 0 or item[1] < previous or item[1] in occupied
                or slots.setdefault(item[0], item[1]) != item[1] or len(set(slots.values())) != len(slots)):
            raise Refusal("projected ranking constraint drift")
        previous = item[1]


def inspect_job(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> dict:
    if "projected-index.json" in inputs:
        compile_module(lean, lib, job, "Projected")
    compile_module(lean, lib, job, "Audit")
    raw = (job / "audited.json").read_bytes()
    if raw != (job / "packet.json").read_bytes() or any(
            (job / name).read_bytes() != data for name, data in inputs.items()):
        raise Refusal("evidence drift")
    packet = json.loads(raw)
    attested(packet["receipt"], inputs, packet.get("omissions"), packet.get("inductive_"),
             packet.get("trace"), packet.get("continuation"))
    if packet["strategy"] == "assumptions":
        return assumed(packet, inputs, scope_at(job))
    if packet["model"] != inputs["model"].decode() or packet["scope"] != json.loads(
            (job / "scope.json").read_bytes()):
        raise Refusal("selection drift")
    scope = scope_at(job)
    projected, constrained = bool(scope["omitted"]), bool(scope["constraints"])
    if (scope["pending"] and not projected) or (projected and inputs["consent"] != b"yes"):
        raise Refusal("projection consent required")
    if packet["semantics"] != "v1.1":
        raise Refusal("unknown semantics")
    if packet["strategy"] == "replay" and packet["states"] > 0:
        engine = "finite"
    elif (packet["strategy"] == "symbolic" and packet["failure"] is None and packet["states"] == 0
            and inducing(inputs)):
        engine = "induction"
    else:
        raise Refusal("strategy mismatch")
    receipt = packet["receipt"]
    if engine == "induction":
        proposed = proposing(inputs) or packet["past"] is not None
        receipt = dict(receipt, invariants="proposed" if proposed else "declared")
    result = dict(receipt=receipt, engine=engine, semantics=packet["semantics"], scope=scope)
    if "projected-index.json" in inputs:
        if (engine != "finite" or not projected or receipt["statement"] != "SourceStatementV11.Claim"
                or packet["failure"] is not None or any(packet.get(key) is not None for key in
                    ("trace", "inductive_", "continuation", "omissions"))):
            raise Refusal("unexpected projected ranking")
        pinned("RankingStatementV11", MANIFESTS["RankingStatementV11.Claim"])
        proof = json.loads((job / "projected.json").read_bytes())
        projected_receipt(proof, inputs["request"].decode(), packet["model"],
                          json.loads(inputs["projected-selection.json"]), scope)
        result["projected_rank"] = receipt["projected_rank"] = proof
    if packet["inductive_"] is not None:
        result["inductive"] = packet["inductive_"]
    if (trace := packet["trace"]) is not None:
        result["trace"] = receipt["trace"] = trace
        if trace["hidden"] is not None:
            result["hidden"] = trace["hidden"]
    if packet.get("continuation") is not None:
        result["continuation"] = packet["continuation"]
    if packet["omissions"] is not None:
        # Each setting that was dropped unjudged, and why it is no part of the check. `scope` lists it as omitted.
        if not projected:
            raise Refusal("omission scope")
        result["omissions"] = packet["omissions"]
    if packet["handlers"] is not None:
        # The effects that the source binds, each with the handler that stands for it.
        result["handlers"] = packet["handlers"]
    if packet["generics"] is not None:
        # The copies of generic functions that the claim is about, and the functions that it says nothing about.
        result["generics"] = packet["generics"]
    if packet["steps"] is not None:
        # The claim covers these, so `scope` does not list them as omitted.
        result["step_properties"] = packet["steps"]
    if packet["refinements"] is not None:
        # Every request with what became of it. `scope` lists the open ones as pending.
        result["refinements"] = packet["refinements"]
    if packet["imports"] is not None:
        # The source of each place in this claim, which is about the one file that the imports make.
        result["imports"] = packet["imports"]
    if packet["symmetry"] is not None:
        result["symmetry"] = {k: v for k, v in packet["symmetry"].items() if v is not None}
    if packet["ranking"] is not None:
        # One entry of `rankings` and the property that it proves. The others stay open, so this is never full.
        if not projected:
            raise Refusal("ranking scope")
        result["ranking"] = packet["ranking"]
    if packet["behavior"] is not None:
        # Every property and every request that states a fairness, by one reading of the fairness.
        if packet["behavior"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        result["behavior"] = {k: v for k, v in packet["behavior"].items() if v is not None}
    if packet["temporal"] is not None:
        # Every property with what became of it, for this request and no other.
        if packet["temporal"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        if engine != "finite":
            raise Refusal("strategy mismatch")
        result["temporal"] = {k: v for k, v in packet["temporal"].items() if v is not None}
    if packet["past"] is not None:
        # Only a full proof of every past property can dispense with a closure.
        if packet["past"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        if engine != "finite":
            entries = packet["past"]["properties"]
            if (json.loads(inputs["engine.json"]) != {"large": True, "history": True}
                    or json.loads(inputs["hint.json"]) is not None or projected or constrained
                    or not entries or any(p["open"] or p["asks"] != "past" for p in entries)):
                raise Refusal("strategy mismatch")
        result["past"] = {k: v for k, v in packet["past"].items() if v is not None}
    if packet["branching"] is not None:
        # The same if one of branching time is decided. There the proof lists every state also of one that fails.
        if packet["branching"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        if engine != "finite":
            raise Refusal("strategy mismatch")
        result["branching"] = {k: v for k, v in packet["branching"].items() if v is not None}
    if packet["chances"] is not None:
        # The same for one about chances, also of one that fails.
        if packet["chances"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        if engine != "finite":
            raise Refusal("strategy mismatch")
        result["chances"] = {k: v for k, v in packet["chances"].items() if v is not None}
    if packet["confined"] is not None:
        # The same within constraints, which the claim names. Again the proof lists every state that they admit.
        if packet["confined"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        if engine != "finite" or not constrained:
            raise Refusal("strategy mismatch")
        result["confined"] = {k: v for k, v in packet["confined"].items() if v is not None}
    if packet["fair"] is not None:
        # The same for the requests whose specs state a fairness, with every clause that each asks for.
        if packet["fair"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        result["fair"] = {k: v for k, v in packet["fair"].items() if v is not None}
    if packet["failure"] is not None:
        return dict(result, status="refuted", failure=packet["failure"], states=packet["states"])
    if projected:
        return dict(result, status="verified-projected")
    if constrained:
        return dict(result, status="verified-full-constrained")
    del result["scope"]
    return dict(result, status="verified-full")


def unproved(result: dict, more: tuple[str, ...] = ()) -> bool:
    """Whether a job ended because its proposal has no proof, or for one of `more` reasons."""
    reason = result.get("reason") or ""
    return bool(UNPROVED.fullmatch(reason)) or reason in more


def proposable(request: dict) -> bool:
    """Whether to try a proof by induction. A violation that the bounded search found goes first: a trace to it, or
    a behavior on which a property fails. A proof by induction leaves the properties out, so it must not end a check
    that has one."""
    found = request.get("engine")
    if request.get("hint") is not None or request.get("stateless"):
        return False
    if found == {"large": True, "history": True} and not request.get("consent"):
        # Ordinary induction omits the properties. Without projection consent only history can succeed.
        return False
    if not isinstance(found, dict):
        return True
    words = found.get("temporal")
    return "trace" not in found and not (isinstance(words, dict) and "lasso" in words)


def proposal_reason(request: dict, receipt: dict) -> str:
    """The last reported obligation is context. A later stop can have a different cause."""
    reason = f"{receipt.get('kind', '-')}: {receipt.get('detail', '-')}"
    if receipt["outcome"] == "open":
        try:
            graph, model = request["graph"], request["model"]
            file = next(f for f in graph["files"] if f["path"] == graph["entry"])
            selected = next(i["Model"] for i in file["ast"]["items"]
                            if "Model" in i and i["Model"]["name"]["text"] == model)
            if f" at {file['path']} byte" not in reason:
                reason += f" for model {model} at {file['path']} byte {selected['span']['lo']}"
        except (KeyError, TypeError, StopIteration):
            pass
        last = receipt.get("last_failed")
        if isinstance(last, str) and last and last != "-" and last not in reason:
            reason += f", last reported obligation: {last}"
    return reason[:600]


def proposal(lean: Path, lib: Path, request: dict, begun: float) -> tuple[Proposed | None, str, str, dict]:
    """What the proposer makes of the request: a proposal or none, its outcome, why there is none, and what it cost.
    Whatever goes wrong here leaves the request to the finite route."""
    cost = dict(cpu_s=0.0, peak_mb=0.0)
    try:
        with tempfile.TemporaryDirectory() as directory:
            job = Path(directory)
            (job / "native").mkdir()
            for named in DISCOVERY:
                (job / "native" / named).symlink_to(writer(lean, lib, named, DISCOVERY))
            (job / "graph.json").write_text(json.dumps(request["graph"], ensure_ascii=False))
            env = {k: v for k, v in os.environ.items() if k not in ("SAMPLE", "JOBS")}
            code, used = limited(
                [sys.executable, "-I", "-B", str(HERE / "induction.py"), str(lib.parent), "native", str(lean),
                 request["model"]], DISCOVERY_SECONDS, DISCOVERY_TIMEOUT, job / "induction.log", job, env)
            cost = dict(cpu_s=used["cpu_s"], peak_mb=used["peak_mb"])
            if code:
                said = (job / "induction.log").read_text(errors="replace").strip().splitlines()[-1:]
                return None, "open", f"the proposer stopped with {code}: {''.join(said)[:300]}", cost
            receipt = json.loads((job / "receipt.json").read_bytes())
            # The proposer counts the processes that it starts, which the cost of its own process leaves out.
            cost = dict(cpu_s=max(cost["cpu_s"], float(receipt.get("discovery_cpu_s", 0))),
                        peak_mb=max(cost["peak_mb"], float(receipt.get("peak_mb", 0))))
            if receipt["outcome"] != "proposed":
                return None, receipt["outcome"], proposal_reason(request, receipt), cost
            found = json.loads((job / "proposal/proposal.json").read_bytes())
            if "keyReplay" in found:
                proof = found["keyReplay"]
                if len(found) != 1 or not (proof == "cycle" or type(proof) is int and proof >= 0):
                    raise Refusal("invalid key proposal")
                fixture = Fixture(request["graph"], request["model"], key_replay=proof)
                covers = dict(steps=proof == "cycle", requests=False, ranking=None)
                return Proposed(fixture, covers, cost, begun), "proposed", "-", cost
            # The plan of the job says where the steps and the requests are.
            options = tuple(x for x in found["options"] if not x.startswith(("edges=", "maps=")))
            covers = dict(steps="step_properties" in found["covers"], requests="refines" in found["covers"],
                          ranking=found["ranking"] if found["claim"] == "ranking" else None)
            fixture = Fixture(found["hint_graph"], found["hint"], options, base=())
            engine = request.get("engine")
            large = isinstance(engine, dict) and "large" in engine
            return Proposed(fixture, covers, cost, begun, large), "proposed", "-", cost
    except (Refusal, subprocess.SubprocessError, MemoryError, OSError, ValueError, KeyError, TypeError) as error:
        return None, "open", f"the proposer failed: {type(error).__name__}: {error}"[:600], cost


def induced(lean: Path, lib: Path, request: dict, digest: str) -> tuple[dict, bool]:
    """What the proof by induction ended with, and whether the proposer found a violation instead."""
    begun = monotonic()
    proposed, outcome, reason, cost = proposal(lean, lib, request, begun)
    if proposed is None:
        stages = {name: dict(processes=0, cpu_s=0.0, peak_mb=0.0) for name in ("proposal", "replay", "audit")}
        stages["proposal"] = dict(processes=1, cpu_s=round(cost["cpu_s"], 2), peak_mb=round(cost["peak_mb"]))
        said = f"no symbolic proof: {reason}"
        logged(lambda: dict(model=request["model"], request=digest, route="proposed", status="unverified",
                            reason=said, statement="-", wall_s=round(monotonic() - begun, 1),
                            discovery_cpu_s=round(cost["cpu_s"], 2), **stages))
        return dict(status="unverified", reason=said, scope=None), outcome == "violation"
    # A job for a proposal hears nothing else of the engine, and leaves a symmetry out.
    asked = dict(request, engine=dict(induction=proposed.covers))
    return attempt(lean, lib, asked, digest, plain=True, proposed=proposed), False


# What a conclusion that is no refutation says, from the least to the most.
STRENGTH = {"verified-projected": 1, "verified-full-constrained": 2, "verified-full": 3}


def stronger(induction: dict, finite: dict, violated: bool) -> dict:
    """The result to give. A violation wins over everything. Else the proof by induction has to say more than the
    finite one, which is otherwise the result, exactly as without a proposer."""
    if violated and finite["status"] in STRENGTH:
        return dict(status="unverified", reason="conflicting evidence: the proposer found a violation",
                    scope=finite.get("scope"))
    if induction["status"] not in STRENGTH:
        return finite
    if finite["status"] == "unverified":
        return induction
    if finite["status"] not in STRENGTH:
        return finite
    ours, theirs = STRENGTH[induction["status"]], STRENGTH[finite["status"]]
    if ours != theirs:
        return induction if ours > theirs else finite
    left = lambda result: {tuple(x) for x in result.get("scope", {}).get("omitted", [])}  # noqa: E731
    return induction if left(induction) < left(finite) else finite


# What can stop a route from outside its own handling, and what a result then says.
STOPPED = (Refusal, MemoryError, subprocess.SubprocessError, OSError, ValueError, KeyError, TypeError)


def stopped(error: BaseException) -> str:
    if isinstance(error, Refusal):
        return str(error)
    if isinstance(error, subprocess.TimeoutExpired):
        return "resource timeout"
    if isinstance(error, MemoryError):
        return "resource limit: memory"
    return "checker unavailable or malformed evidence"


def hinting(result: dict, request: dict) -> dict:
    """A refusal of a model past the cap also says that its states were not replayed, and how to ask for more."""
    found = request.get("engine")
    if result["status"] != "unverified" or not (isinstance(found, dict) and "large" in found):
        return result
    said = f"{result['reason']}; its states were not replayed, since there are more than {request['limit']}"
    said += " (raise --experimental-source-limit to try a larger closure)"
    return dict(result, reason=said)


def fair_reach(lean: Path, lib: Path, request: dict, digest: str) -> dict | None:
    """The engine comparison selects the route. Only the graph supplies the proof."""
    expected = request.get("fair_reach")
    if expected is None or request.get("hint") is not None:
        return None
    if not request["consent"] and any(k == "expect" for k, _ in expected["settings"]):
        return None
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        begun = monotonic()
        outcome = dict(status="unverified", reason="no fair path or obstruction proved", statement="-")
        try:
            inputs = stage(job, request, digest)
            for module in ("FairReachReview", "FairReachConfirm"):
                name = module + ".lean"
                inputs[name] = (HERE / name).read_bytes()
                (job / name).write_bytes(inputs[name])
                compile_module(lean, lib, job, module)
                if (job / "open").exists():
                    outcome["reason"] = (job / "open").read_text()
                    return None
            if any((job / name).read_bytes() != data for name, data in inputs.items()):
                raise Refusal("fair reachability input drift")
            result = json.loads((job / "audited.json").read_bytes())
            receipt = result["receipt"]
            attested(receipt, inputs)
            if (receipt["statement"] != "FairReachStatementV11.Claim"
                    or receipt["fair_reach"] != expected or result["fair_reach"] != expected):
                raise Refusal("fair reachability drift")
            outcome.update(status=result["status"], reason="-", statement=receipt["statement"])
            return result
        except STOPPED as error:
            outcome["reason"] = stopped(error)
            return None
        finally:
            logged(lambda: dict(model=request["model"], request=digest, route="fair_reach", **outcome,
                                wall_s=round(monotonic() - begun, 1), **costs(job)))


def excluded_successor(lean: Path, lib: Path, request: dict, digest: str) -> dict | None:
    """The engine comparison selects the route. Only the graph supplies the proof."""
    found = request.get("engine")
    if not isinstance(found, dict) or "excluded_invariant" not in found or request.get("hint") is not None:
        return None
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        begun = monotonic()
        outcome = dict(status="unverified", reason="no excluded successor proved", statement="-")
        try:
            inputs = stage(job, request, digest)
            for module in ("ExcludedPropose", "ExcludedReview", "ExcludedConfirm"):
                name = module + ".lean"
                inputs[name] = (HERE / name).read_bytes()
                (job / name).write_bytes(inputs[name])
                compile_module(lean, lib, job, module)
                if (job / "open").exists():
                    outcome["reason"] = (job / "open").read_text()
                    return None
            if any((job / name).read_bytes() != data for name, data in inputs.items()):
                raise Refusal("excluded successor input drift")
            result = json.loads((job / "audited.json").read_bytes())
            receipt = result["receipt"]
            attested(receipt, inputs)
            if (receipt["statement"] != "ExcludedStatementV11.Claim"
                    or result["status"] != "refuted-at-excluded-successor"
                    or receipt["excluded_successor"] != result["excluded_successor"]
                    or result["excluded_successor"] != dict(invariant=found["excluded_invariant"],
                            constraints=result["scope"]["constraints"], trace=[s["state"] for s in found["trace"]])):
                raise Refusal("excluded successor drift")
            outcome.update(status=result["status"], reason="-", statement=receipt["statement"])
            return result
        except STOPPED as error:
            outcome["reason"] = stopped(error)
            return None
        finally:
            logged(lambda: dict(model=request["model"], request=digest, route="excluded_successor", **outcome,
                                wall_s=round(monotonic() - begun, 1), **costs(job)))


def recurrence(lean: Path, lib: Path, request: dict, digest: str) -> dict | None:
    """Try one conditional implication. No evidence for it can suppress a refutation.
    The engine supplies a size bound and a comparison, never the premise status."""
    found = request.get("engine")
    if not isinstance(found, dict) or "certificate" not in found or request.get("hint") is not None:
        return None
    words = found.get("temporal", {}).get("answers", [])
    if "holds" not in words or {"fails", "unclosed"} & set(words):
        return None
    # Avoid an extra process for sources without the required step operator.
    if '"steps_to"' not in json.dumps(request["graph"]):
        return None
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        begun, spent = monotonic(), 0.0
        outcome = dict(status="unverified", reason="no checked conditional recurrence", statement="-")

        def compile_one(name: str, body: str) -> None:
            nonlocal spent
            (job / f"{name}.lean").write_text(body)
            spent += compile_module(lean, lib, job, name)
            if spent > PROOF_SECONDS:
                raise Refusal(PROPOSAL_OVERSPENT)

        try:
            inputs = stage(job, request, digest)
            compile_one("SelectRule", """import V11RecurrenceSearch
#eval show IO Unit from do
  let some limit := (← IO.FS.readFile "limit").toNat? | throw (IO.userError "invalid limit")
  F0.V11.Search.proposeRecurrence "graph.json" (← Report.model) limit true
""")
            lines = (job / "SelectRule.log").read_text().splitlines()
            for line in lines:
                match = re.fullmatch(r"conditional (\d+)\.(\d+) (unknown|witnessed|impossible)", line)
                if match and int(match[2]) < len(words) and words[int(match[2])] == "holds":
                    break
            else:
                return None
            pos, idx, premise = match.groups()
            count = len(json.loads((job / "cert.json").read_bytes())["states"])
            if not 0 < count <= request["limit"]:
                return None
            render = runpy.run_path(str(HERE.parent / "v11_recurrence/run.py"))["modules"]
            for name, body in render(request["model"], f"{pos}.{idx}", count, False, premise).items():
                compile_one("RecurrenceAudit" if name == "Audit" else name, body)
            if any((job / name).read_bytes() != data for name, data in inputs.items()):
                raise Refusal("recurrence input drift")
            result = json.loads((job / "audited.json").read_bytes())
            receipt = result["receipt"]
            attested(receipt, inputs)
            proof = dict(position=int(pos), index=int(idx), premise=premise, condition="each-guard-eventually-always")
            if (receipt["statement"] != "RecurrenceStatementV11.Claim"
                    or receipt["conditional_recurrence"] != proof or result["conditional_recurrence"] != proof
                    or result["confined"]["request"] != digest):
                raise Refusal("recurrence obligation drift")
            if result["scope"]["omitted"] and not request["consent"]:
                return None
            outcome.update(status=result["status"], reason="-", statement=receipt["statement"])
            return result
        except STOPPED as error:
            outcome["reason"] = stopped(error)
            return None
        finally:
            logged(lambda: dict(model=request["model"], request=digest, route="recurrence", **outcome,
                                wall_s=round(monotonic() - begun, 1), **costs(job)))


def progress_job(lean: Path, lib: Path, job: Path, request: dict, digest: str) -> dict[str, bytes]:
    """Run the fair selector on the same inputs as the other proofs. Only an audited success writes a result."""
    inputs = stage(job, request, digest)
    native = job / "native"
    native.mkdir()
    for name in (*DISCOVERY, "progresshint"):
        (native / name).symlink_to(writer(lean, lib, name))
    env = dict(os.environ, JOBS=str(WORKERS))
    env.pop("SAMPLE", None)
    code, _ = limited([sys.executable, "-I", "-B", str(HERE / "progress.py"), str(lib.parent), str(lean)],
                      ATTEMPT_SECONDS, DISCOVERY_TIMEOUT, job / "progress.log", job, env, JOB_MEMORY)
    if code:
        raise Refusal("progress checker failed")
    if any((job / name).read_bytes() != data for name, data in inputs.items()):
        raise Refusal("progress input drift")
    return inputs


def progress(lean: Path, lib: Path, request: dict, digest: str, previous: dict) -> dict:
    """Try one stronger statement for open temporal duties, after the other routes have finished.
    A failed search can leave the old omissions in place. A malformed success releases nothing."""
    wanted = request.get("progress")
    if not wanted or previous["status"] not in ("verified-projected", "unverified"):
        return previous
    if wanted["constrained"] is not False:
        return previous
    # A progress receipt cannot carry either declaration, even if the
    # previous proof covered it. The selector must close every omission.
    if {"inductive", "hidden", "trace"} & previous.keys():
        return previous
    if scope := previous.get("scope"):
        omitted = {key for key, _ in scope["omitted"]}
        temporal = {"properties", "fairness"}
        if scope["pending"] or scope["constraints"] or not temporal <= omitted <= temporal | {"step_properties"}:
            return previous
    if previous["status"] == "unverified" and not previous["reason"].startswith(
            ("limit: state count", "projection consent required", "no symbolic proof")):
        return previous
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        begun = monotonic()
        attempt = dict(status="unverified", reason="progress interrupted before a result")
        try:
            inputs = progress_job(lean, lib, job, request, digest)
            if not (job / "audited.json").exists():
                attempt = dict(status="unverified")
                return previous
            result = json.loads((job / "audited.json").read_bytes())
            attested(result["receipt"], inputs)
            if (result["receipt"]["statement"] != "ProgressStatementV11.Claim"
                    or result["engine"] != "induction" or result["status"] != "verified-full" or "scope" in result
                    or result["progress"] != dict(request=digest, properties=wanted["properties"], strong=wanted["strong"])):
                raise Refusal("progress obligation drift")
            attempt = result
            return result
        except STOPPED as error:
            attempt = dict(status="unverified", reason=stopped(error))
            raise
        finally:
            logged(lambda: progress_line(job, request["model"], digest, attempt, begun))


def progress_line(job: Path, model: str, digest: str, attempt: dict, begun: float) -> dict:
    """A separate attempt even when we return the earlier result. Only read the selector's note for logging."""
    reason = attempt.get("reason", "-")
    if attempt["status"] == "unverified" and reason == "-":
        try:
            reason = (job / "progress.log").read_text().strip()[:400]
        except (OSError, ValueError):
            reason = ""
        reason = reason or "no fair progress certificate"
    return dict(model=model, request=digest, route="progress", status=attempt["status"], reason=reason,
                statement=attempt.get("receipt", {}).get("statement", "-"),
                wall_s=round(monotonic() - begun, 1), **costs(job, progress=True))


def declared_spec(lean: Path, lib: Path, request: dict, digest: str) -> dict | None:
    """A complete constrained proof only. On refusal keep every ordinary route available."""
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        inputs = stage(job, request, digest)
        if "original.json" not in inputs:
            return None
        (job / "bin").mkdir()
        name = "proposerankedmap"
        (job / "bin" / name).symlink_to(writer(lean, lib, name))
        begun = monotonic()
        script = HERE.parent / "v11_ranked_map/spec_run.py"
        try:
            code, _ = limited([sys.executable, "-I", "-B", str(script), str(lib)], ATTEMPT_SECONDS,
                              DISCOVERY_TIMEOUT, job / "spec.log", job, dict(os.environ), JOB_MEMORY)
        except (subprocess.TimeoutExpired, MemoryError) as error:
            reason = type(error).__name__
        else:
            reason = (job / "spec.log").read_text()[-500:] if code else None
        if reason is not None:
            logged(lambda: dict(model=request["model"], request=digest, route="spec_rank",
                                status="unverified", reason=reason,
                                statement="-", wall_s=round(monotonic() - begun, 1), **costs(job)))
            return None
        if any((job / key).read_bytes() != data for key, data in inputs.items() if key != "graph.json"):
            raise Refusal("spec ranking input drift")
        proof = json.loads((job / "inventory.json").read_bytes())
        receipt = dict(statement="SpecRankStatementV11.Claim", request=digest, invariants="declared")
        inductive = proof.pop("inductive_")
        constraints = proof.pop("constraints")
        attested(receipt, inputs, inductive=inductive)
        logged(lambda: dict(model=request["model"], request=digest, route="spec_rank",
                            status="verified-full-constrained", reason="-", statement=receipt["statement"],
                            wall_s=round(monotonic() - begun, 1), **costs(job)))
        return dict(status="verified-full-constrained", semantics="v1.1", engine="induction",
                    receipt=receipt, spec_rank=dict(proof, digest=digest), inductive=inductive,
                    scope=dict(constraints=constraints, pending=[], omitted=[]))


def check(request: dict, digest: str | None = None) -> dict:
    """Replay violations first. Past the finite cap, check an explicit induction argument
    before asking for a proposal. Try complete property evidence before safety induction."""
    lean = compiler()
    lib = library(lean)
    if "projected_rank" in request:
        # Replay the original state projection alone. The ranking must not borrow
        # temporal answers or discharge even one of its omitted settings.
        digest = digest or digest_of(request)
        engine = request.get("engine")
        if (request.get("consent") is not True or request.get("hint") is not None
                or not isinstance(engine, dict) or "certificate" not in engine
                or "trace" in engine or "lasso" in engine.get("temporal", {})
                or any(w in ("fails", "unclosed") for w in engine.get("temporal", {}).get("answers", []))):
            raise Refusal("unexpected projected ranking")
        result = attempt(lean, lib, dict(request, engine={"certificate": engine["certificate"]}),
                         digest, plain=True)
        if result["status"] != "unverified":
            return result
        # An inconclusive rank is no counterexample. Independent temporal
        # replay may still decide the property on the original request.
        request = dict(request)
        del request["projected_rank"]
    if result := excluded_successor(lean, lib, request, digest or digest_of(request)):
        return result
    if not proposable(request):
        return hinting(searched(lean, lib, request, digest), request)
    digest = digest or digest_of(request)
    found = request.get("engine")
    past = isinstance(found, dict) and "large" in found
    if request.get("spec_rank") is True:
        if result := declared_spec(lean, lib, request, digest):
            return result

    def ordinary() -> dict:
        try:
            return searched(lean, lib, request, digest)
        except STOPPED as error:
            return dict(status="unverified", reason=stopped(error), scope=None)

    if result := fair_reach(lean, lib, request, digest):
        return result
    if conditional := recurrence(lean, lib, request, digest):
        return conditional

    other = None
    # For some failed properties and fair refinements the engine sends a closure
    # without a loop. Try to reconstruct the counterexample before induction.
    # Only a checked refutation settles it. Reuse any other result below.
    if isinstance(found, dict) and "certificate" in found and (
            "fails" in found.get("temporal", {}).get("answers", []) or "fails" in found.get("fair", [])):
        other = ordinary()
        if other["status"] == "refuted":
            return other

    # Above the cap only history induction can cover the past properties.
    # Otherwise give a declared argument its attempt before discovery.
    if found == {"large": True, "history": True}:
        other = ordinary()
        if other["status"] in ("verified-full", "refuted"):
            return other
    elif found == {"large": True} and declarations(request["graph"], request["model"]).get("inductive"):
        other = ordinary()
        if other["status"] == "refuted" or (other["status"] in STRENGTH and "inductive" in other):
            return other
    # Safety induction leaves temporal duties open. When the engine has
    # positive answers and a closure, let Lean try the whole request first.
    if isinstance(found, dict) and "certificate" in found:
        answers = found.get("temporal", {}).get("answers", []) + found.get("fair", [])
        if answers and all(word == "holds" for word in answers):
            other = ordinary()
            if other["status"] in ("verified-full", "verified-full-constrained", "refuted"):
                return other
    # Select loads the same source before reading any proposal. A module
    # resolution failure cannot be repaired by a different certificate.
    if (other is not None and other["status"] == "unverified"
            and other["reason"].startswith("unsupported source: modules: ")):
        return hinting(other, request)
    try:
        induction, violated = induced(lean, lib, request, digest)
    except STOPPED as error:
        # The other route still runs.
        induction, violated = dict(status="unverified", reason=f"no symbolic proof: {stopped(error)}", scope=None), False
    if induction["status"] == "verified-full":
        return induction
    if past and "history" not in found and induction["status"] in STRENGTH:
        return induction if violated else progress(lean, lib, request, digest, induction)
    if other is None:
        other = ordinary()
    result = stronger(induction, other, violated)
    # A refusal names both routes. It starts as the other one does, which the ledgers sort by.
    if result["status"] == "unverified" and induction["status"] == "unverified":
        # Without an attempt, a model past the cap has only the limit.
        named = past and not result["reason"].startswith("limit: state count")
        route = "on the finite route"
        if named:
            route = "by history induction" if "history" in found else "from the declared invariants"
        result = dict(result, reason=f"{result['reason']} ({route}); by the proposer: {induction['reason']}")
    if not violated:
        result = progress(lean, lib, request, digest, result)
    return hinting(result, request)


def resource_note(job: Path, request: dict, error: BaseException) -> str:
    """Use the failing compiler's own module. Other workers may have finished later."""
    module = getattr(error, "module", None)
    if not module:
        return ""
    phase = {"Propose": "proposal", "Subject": "model setup", "Bound": "model binding",
             "Audit": "proof audit", "Verify": "verification"}.get(module, "proof replay")
    if module.startswith("Slots"):
        phase = "successor slot construction"
    if module.startswith("Part"):
        try:
            plan = json.loads((job / "plan.json").read_bytes())
            if plan["route"] in ("slots", "slotsC") or (plan["route"] == "whole" and plan["safe"]):
                phase = "closure replay"
        except (OSError, KeyError, TypeError, ValueError):
            pass
    note = f" during {phase} ({module})"
    try:
        graph, model = request["graph"], request["model"]
        file = next(f for f in graph["files"] if f["path"] == graph["entry"])
        selected = next(i["Model"] for i in file["ast"]["items"] if "Model" in i and i["Model"]["name"]["text"] == model)
        return f"{note} for model {model} at {file['path']} byte {selected['span']['lo']}"
    except (KeyError, TypeError, StopIteration):
        return note


def searched(lean: Path, lib: Path, request: dict, digest: str | None = None) -> dict:
    """Retry on the original reasons. Only report the final attempt's note to the caller."""
    notes: list[str] = []
    result = finite_attempts(partial(attempt, lean, lib, notes=notes), request, digest)
    return dict(result, reason=result["reason"] + notes[-1]) if notes else result


def finite_attempts(run: Callable[..., dict], request: dict, digest: str | None) -> dict:
    """The finite route: what the engine proposes, or else a search."""
    routes: list[str] = []
    result = run(request, digest, routes=routes)
    # Continuation evidence accompanies the closure, so its route is still whole or slots.
    optional = routes[-1:] == ["orbit"] or "continuation" in routes
    plain = optional and unproved(result, ("resource timeout", "resource limit"))
    if plain:
        # The safety proof can still succeed with the setting left open.
        result = run(request, digest, plain)
    found = request.get("engine")
    retryable = ("resource timeout", "resource limit")
    for words in ("chances", "branching", "past"):
        if (request.get("hint") is None and isinstance(found, dict) and found.get(words) is not None
                and unproved(result, retryable)):
            # A claim that leaves branching time open, then the past and deadlines, may still have a proof.
            found = {k: v for k, v in found.items() if k != words}
            request = dict(request, engine=found)
            result = run(request, digest, plain)
    if request.get("hint") is None and isinstance(found, dict) and unproved(result, retryable):
        if found.get("fair") is not None and found.get("temporal") is not None:
            # Keep a provable fair refinement first, then a provable temporal property, before dropping both.
            for omit in (("temporal",), ("fair",), ("fair", "temporal")):
                if not unproved(result, retryable):
                    break
                reduced = {k: v for k, v in found.items() if k not in omit}
                result = run(dict(request, engine=reduced), digest, plain)
                if not unproved(result, retryable) or omit == ("fair", "temporal"):
                    found = reduced
                    request = dict(request, engine=found)
        else:
            for words in ("fair", "temporal"):
                if found.get(words) is not None and unproved(result, retryable):
                    found = {k: v for k, v in found.items() if k != words}
                    request = dict(request, engine=found)
                    result = run(request, digest, plain)
    # The engine already established that a history job has too many states for finite replay.
    if found == {"large": True, "history": True}:
        return result
    # What the engine proposed is only a shortcut. Without a proof Lean searches as if there were none.
    if request.get("hint") is None and request.get("engine") is not None and unproved(result):
        return run(dict(request, engine=None), digest, plain)
    return result


def replay_context(request: dict, error: BaseException) -> str:
    """A batch failure identifies the obligations in that batch, never which one failed."""
    part = getattr(error, "replay_part", None)
    if not part:
        return ""
    name, claims = part
    labels = {"first": "initialization", "startframe": "initialization frames", "frame": "step frames",
              "own": "state checks", "step": "step", "judge": "step property initialization", "edge": "step properties",
              "restx": "rank state checks", "nearx": "rank non-increase", "helpx": "helper rank decrease"}
    kinds = dict.fromkeys(labels.get(c.family or c.name.rstrip("0123456789"), "refinement") for c in claims)
    if str(error) in (OVERSPENT, PROPOSAL_OVERSPENT):
        phases = {"Subject": "model setup", "Bound": "model binding", "Verify": "final verification"}
        work = ", ".join(kinds) or phases.get(name, "proof replay")
        note = f" before {name} ({work})"
    else:
        note = f", {name} covers {', '.join(kinds)}"
    try:
        graph, model = request["graph"], request["model"]
        file = next(f for f in graph["files"] if f["path"] == graph["entry"])
        selected = next(i["Model"] for i in file["ast"]["items"] if "Model" in i and i["Model"]["name"]["text"] == model)
        return f"{note} for model {model} at {file['path']} byte {selected['span']['lo']}"
    except (KeyError, TypeError, StopIteration):
        return note


def ended(job: Path, reason: str, request: dict, error: BaseException) -> str:
    """The reason of a job that has a symbolic certificate and no proof from it says so. That also keeps `check` from
    asking again: there is one attempt by induction and no more."""
    lost = UNPROVED.fullmatch(reason) or reason in ("resource timeout", "resource limit", OVERSPENT, PROPOSAL_OVERSPENT)
    if lost and any((job / name).exists() for name in ("sym.json", "key.json")):
        return f"no symbolic proof: {reason}{replay_context(request, error)}"
    return reason


def logged(line: Callable[[], dict]) -> None:
    """Add a line for an attempt to the log of costs, if there is one. An exception here would take the place of a
    result, so the line is lost instead, and stderr says so."""
    if place := os.getenv("SPOCK_SOURCE_COSTS"):
        try:
            said = json.dumps(line()) + "\n"
            with Path(place).open("a") as log:
                log.write(said)
        except Exception as error:
            print(f"attempt log: {type(error).__name__}: {error}", file=sys.stderr)


def selection_note(job: Path, properties: list[dict]) -> tuple[str, list[dict]] | None:
    """A partial proof may carry a note about precisely the occurrences that are still open."""
    try:
        note = json.loads((job / "selection.json").read_bytes())
        why, entries = note["why"], note["properties"]
        if not isinstance(why, str) or not isinstance(entries, list):
            return None
        places = {(p["position"], p["index"]) for p in entries if "standing" in p}
        if len(places) != len(entries) or properties and places != {(p["position"], p["index"]) for p in properties}:
            return None
        return why, properties or entries
    except (OSError, ValueError, KeyError, TypeError):
        return None


def setting_sources(request: dict) -> dict[str, dict]:
    """Best-effort locations for messages only. A replacement keeps its inherited slot but has its own span."""
    files = request["graph"]["files"]
    if not files:
        return {}
    models = {item["Model"]["name"]["text"]: item["Model"] for item in files[0]["ast"]["items"] if "Model" in item}
    sources = {}
    model = request["model"]
    while current := models.pop(model, None):
        for entry in current["entries"]:
            if "Set" in entry:
                sources.setdefault(entry["Set"]["key"]["text"], entry["Set"])
            elif "Refines" in entry:
                sources.setdefault("refines", entry["Refines"])
        # A new spec clears inherited fairness. Point to the spec selection if it supplies fairness.
        if spec := next((e["Spec"] for e in current["entries"] if "Spec" in e), None):
            sources.setdefault("fairness", spec)
        if not current["base"]:
            break
        model = current["base"]["text"]
    return sources


def source_place(request: dict, source: dict) -> str:
    if span := source.get("span"):
        return f" at {request['graph']['files'][0]['path']} bytes {span['lo']}..{span['hi']}"
    return ""


def attempt_reason(job: Path, request: dict, result: dict, proposed: Proposed | None) -> str:
    """The attempt log can explain what a receipt leaves out. The receipt itself stays unchanged."""
    if result["status"] != "verified-projected" or result.get("reason") not in (None, "", "-"):
        return result.get("reason", "-")
    scope = result["scope"]
    sources = setting_sources(request)
    left = ", ".join(f"{name}@{position}" + source_place(request, sources.get(name, {}))
                     for name, position in scope["omitted"])
    names = {name for name, _ in scope["omitted"]}
    details: list[str] = []
    engine = request.get("engine")
    if (proposed and proposed.large) or (isinstance(engine, dict) and "large" in engine):
        details.append(f"state count exceeds the finite replay limit of {request['limit']}")
    if rank := result.get("ranking"):
        details.append(f"only rankings@{rank['position']}[{rank['index']}] proved {rank['property']}")
    # Prefer open occurrences in the checked result over the selector's best-effort notes.
    properties = [entry for part in ("behavior", "temporal", "past", "branching", "chances", "confined")
                  for entry in result.get(part, {}).get("properties", []) if entry["open"]]
    if "properties" in names or "fairness" in names:
        if result["engine"] == "induction":
            if not rank and "properties" in names:
                details.append("induction covers safety with no property ranking selected")
            elif not rank:
                details.append("safety induction does not establish fair continuation")
        elif note := selection_note(job, properties):
            why, properties = note
            details.append(why)
        elif not properties:
            if "properties" not in names and scope["pending"]:
                details.append("fairness remains open with a pending refinement")
            elif names.isdisjoint({"properties", "refines"}):
                details.append("no standalone proof of fair continuation")
            elif "properties" in names and isinstance(engine, dict) and "temporal" not in engine:
                details.append("no temporal answer supplied for replay")
            else:
                details.append("no temporal proof selected for replay")
    for entry in properties:
        standing = entry["standing"]
        if isinstance(standing, dict):
            standing = json.dumps(standing, ensure_ascii=False)
        details.append(f"properties@{entry['position']}[{entry['index']}] open ({standing})")
    for position, target, mapping in scope["pending"]:
        details.append(f"refines@{position} pending for {'::'.join(target)} via {'::'.join(mapping)}")
    if "symmetry" in names:
        types = sources.get("symmetry", {}).get("value", {}).get("kind", {}).get("Seq")
        if types is not None and len(types) != 1:
            details.append(f"orbit replay requires one symmetric type, got {len(types)}")
        elif result.get("refinements") or scope["pending"]:
            details.append("orbit replay does not cover refinements")
        elif result.get("step_properties"):
            details.append("orbit replay does not cover step properties")
        else:
            details.append("no proof of symmetry under atom renaming")
    if "inductive" in names:
        details.append("the proof does not certify the declared predicates as inductive")
    if "expect" in names:
        details.append("test expectation outside the claim")
    if "hidden" in names:
        details.append("the claim does not cover hiding")
    return f"projected: {left}" + (" (" + ", ".join(details) + ")" if details else "")


def attempt_line(job: Path, request: dict, inputs: dict[str, bytes], result: dict,
                 proposed: Proposed | None) -> dict:
    plan = job / "plan.json"
    stages = costs(job)
    line = dict(model=request["model"], request=inputs["request"].decode(),
                route=json.loads(plan.read_bytes())["route"] if plan.exists() else "-",
                status=result["status"], reason=attempt_reason(job, request, result, proposed),
                statement=result.get("receipt", {}).get("statement", "-"))
    if result["status"] == "verified-projected" and result.get("scope"):
        line["omitted"] = result["scope"]["omitted"]
    if proposed is not None:
        # The proposer is part of this attempt, and the route says so.
        line["route"] = "proposed"
        of = stages["proposal"]
        # What PROOF_SECONDS limits: the writers and the kernel, without the search of the proposer.
        line["proof_cpu_s"] = round(of["cpu_s"] + stages["replay"]["cpu_s"], 2)
        line["discovery_cpu_s"] = round(proposed.cost["cpu_s"], 2)
        stages["proposal"] = dict(processes=of["processes"] + 1, cpu_s=round(of["cpu_s"] + proposed.cost["cpu_s"], 2),
                                  peak_mb=round(max(of["peak_mb"], proposed.cost["peak_mb"])))
        line["wall_s"] = round(monotonic() - proposed.begun, 1)
    return line | stages


def attempt(lean: Path, lib: Path, request: dict, digest: str | None = None, plain: bool = False,
            routes: list[str] | None = None, proposed: Proposed | None = None,
            notes: list[str] | None = None) -> dict:
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        inputs = stage(job, request, digest, plain)
        # A signal can unwind the job before either a result or a refusal reaches us.
        # Only the log in finally sees this value. The interruption still propagates.
        result = dict(status="unverified", reason="attempt interrupted before a result")
        note = ""
        try:
            try:
                propose(lean, lib, job, inputs, STATELESS_SECONDS if request.get("stateless") else None,
                        *((proposed.fixture,) if proposed else ()))
            finally:
                if routes is not None and (job / "orbit.begun").exists():
                    routes.append("orbit")
                if routes is not None and (job / "continuation.begun").exists():
                    routes.append("continuation")
            if routes is not None:
                routes.append(json.loads((job / "plan.json").read_bytes())["route"])
            prove(lean, lib, job, inputs)
            result = inspect_job(lean, lib, job, inputs)
            job = retain_audit(job, inputs, result)
            return result
        except subprocess.TimeoutExpired as error:
            scope = scope_at(job) if (job / "scope.json").exists() else None
            result = dict(status="unverified", reason=ended(job, "resource timeout", request, error), scope=scope)
            if notes is not None and result["reason"] == "resource timeout":
                note = resource_note(job, request, error)
            return result
        except Refusal as error:
            raw = (job / "refusal").read_text() if (job / "refusal").exists() else str(error)
            reason = ended(job, raw, request, error)
            if request.get("hint") is not None and UNPROVED.fullmatch(reason):
                reason = "hint rejected: no proof"
            scope = scope_at(job) if (job / "scope.json").exists() else None
            result = dict(status="unverified", reason=reason, scope=scope)
            if notes is not None and reason == "resource limit":
                note = resource_note(job, request, error)
            return result
        finally:
            if notes is not None:
                notes[:] = [note] if note else []
            shown = dict(result, reason=result["reason"] + note) if note else result
            logged(lambda: attempt_line(job, request, inputs, shown, proposed))


# The processes of a job by what they are for. All others replay the proof.
STAGES = {"FairDuePropose": "proposal", "FairDueConfirm": "audit",
          "FairPastPropose": "proposal", "FairPastConfirm": "audit", "Grade": "audit", "FairReachConfirm": "audit", "ExcludedPropose": "proposal", "ExcludedConfirm": "audit", "SpecAudit": "audit", "RecurrenceAudit": "audit", "SelectRule": "proposal", "Propose": "proposal", "symhint": "proposal", "rankhint": "proposal", "pasthint": "proposal", "Audit": "audit"}


def costs(job: Path, progress: bool = False) -> dict[str, dict]:
    """What the proposal, the replay in the kernel and the audit used, apart from each other. A measurement and no more:
    no result has it, because two runs of one request must agree."""
    total = {name: dict(processes=0, cpu_s=0.0, peak_mb=0.0) for name in ("proposal", "replay", "audit")}

    def add(stage: str, cpu: float, peak: float) -> None:
        of = total[stage]
        of["processes"] += 1
        of["cpu_s"] = round(of["cpu_s"] + cpu, 2)
        of["peak_mb"] = round(max(of["peak_mb"], peak))

    if progress:
        # Auto uses v11_sym's per-process tally. The optional proposer has its own receipt.
        for log in job.glob("*/stages.tsv"):
            for line in log.read_text().splitlines():
                name, seconds, peak = line.split("\t")
                add("proposal" if name in ("writer", "progress_writer") else "audit" if name.endswith("Audit")
                    else "replay", float(seconds), float(peak))
            receipt = log.parent / "proposer/answer/receipt.json"
            if receipt.exists():
                row = json.loads(receipt.read_bytes())
                if row.get("discovery_cpu_s", "-") != "-":
                    add("proposal", float(row["discovery_cpu_s"]), float(row["peak_mb"]))
    else:
        log = job / "costs.jsonl"
        for line in log.read_text().splitlines() if log.exists() else ():
            cost = json.loads(line)
            add(STAGES.get(cost["process"], "replay"), cost["cpu_s"], cost["peak_mb"])
    return total


def orphaned(parent: int) -> None:
    """The binary stops this process group itself. If it is killed, nobody does, so ask who the parent is."""
    while os.getppid() == parent:
        sleep(0.5)
    os.killpg(os.getpgrp(), signal.SIGTERM)
    # This process may end sooner, and this thread with it. Then `supervised` has the last word.
    sleep(3)
    os.killpg(os.getpgrp(), signal.SIGKILL)


def supervised() -> None:
    """The limits of a run are the binary's (spock/crates/spock/src/source_certificate/run_limits.rs). Here only: the
    files are removed when it stops the run, no process outlives it, and no more Lean processes start at once than have 2 GB
    each. How many there are changes no result."""
    global WORKERS, SMALL, HEAVY, MARKER
    parent = int(os.environ.pop("SPOCK_SOURCE_PARENT", "0"))
    # The binary makes this process the head of a group. Another program between the two has to look after this one itself.
    if parent and os.getpgrp() == os.getpid():
        stopped_by_signal = False

        def stop(*_: object) -> None:
            # Once, so that a second signal does not interrupt the removal of the files.
            nonlocal stopped_by_signal
            if not stopped_by_signal:
                stopped_by_signal = True
                sys.exit(1)

        def last() -> None:
            """After every other cleanup. What this process started may have ignored the signal, and nobody else may be left
            to end it. The result is not wanted any more, so neither is the exit code."""
            if stopped_by_signal or os.getppid() != parent:
                os.killpg(os.getpgrp(), signal.SIGKILL)

        signal.signal(signal.SIGTERM, stop)
        atexit.register(last)
        if os.getppid() != parent:
            sys.exit("the binary ended before the check began")
        threading.Thread(target=orphaned, args=(parent,), daemon=True).start()
    if marker := os.environ.pop("SPOCK_SOURCE_SETUP", None):
        MARKER = Path(marker)
    if memory := int(os.environ.pop("SPOCK_SOURCE_MEMORY_MB", "0")):
        WORKERS, SMALL, HEAVY = (max(1, min(n, memory // 2048)) for n in (WORKERS, SMALL, HEAVY))


def main() -> None:
    if sys.argv[1:] == ["--empty-init-grade"] and not __debug__:
        sys.exit("initializer audit requires unoptimized Python")
    supervised()
    try:
        raw = sys.stdin.buffer.read()
        if sys.argv[1:] == ["--fair-deadline"]:
            sys.stdout.buffer.write(fair_deadline(raw))
            return
        if "--fair-deadline" in sys.argv[1:]:
            raise Refusal("incompatible deadline options")
        if sys.argv[1:] == ["--fair-past"]:
            sys.stdout.buffer.write(fair_past(raw))
            return
        if sys.argv[1:] == ["--empty-init-grade"]:
            sys.stdout.buffer.write(initializer_grade(raw))
            return
        if sys.argv[1:] == ["--grade"]:
            print(json.dumps(test_grade(raw)))
            return
        result = check(json.loads(raw), sha256(raw).hexdigest())
        if MARKER is not None and sys.argv[1:] == ["--keep-audit"]:
            try:
                (MARKER.parent / digest_of(result)).rename(MARKER.parent / "settled")
            except OSError:
                pass  # No retained theorem for this route.
    except STOPPED as error:
        result = dict(status="unverified", reason=stopped(error))
    print(json.dumps(result))


if __name__ == "__main__":
    main()
