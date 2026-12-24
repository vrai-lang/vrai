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
               "V11Core V11Elab V11Link V11Admit V11System V11Replay V11Constrain V11ConstrainCert "
               "V11Agree V11Quote V11Cert V11Witness V11Search V11Audit V11Step V11StepCert V11StepQuote "
               "V11Refine V11RefineCert V11RefineQuote V11RefineSearch V11Handle V11HandleCommit V11HandleRead "
               "V11HandleCert V11HandleQuote V11AssumeEval V11Assume V11AssumeCert V11AssumeRules V11AssumeQuote "
               "V11Specialize V11SpecializeRead V11SpecializeCert V11SpecializeQuote "
               "V11Temporal V11TemporalCert V11TemporalQuote V11TemporalSearch"),
    ("../statement_v11", "SourceStatementV11 StepStatementV11 RefineStatementV11 AssumeStatementV11 "
                         "LanguageStatementV11 TemporalStatementV11"),
    ("../v11_cert", "V11Fast V11FastC V11Slice V11Span V11StepFast V11RefineFast V11Load V11Hint V11FastAudit "
                    "V11AssumeFast V11AssumeHint V11TemporalFast"),
    ("../v11_sym", "SymValue SymLinear SymEval SymSound SymTotal SymFrame SymCover SymCert SymStart SymInduct "
                   "SymEdge SymRead SymAudit SymHint"),
    (".", "Report SymReport Select Release"),
)
# Which sources get a symbolic proof, and from which hint.
REGISTRY = HERE / "symbolic.tsv"
SOURCES = {("Surface/" if directory.endswith("/Surface") else "") + name:
           HERE / directory / f"{name}.lean" for directory, names in GROUPS for name in names.split()}


# CPU seconds that one Lean process may use.
LIBRARY_SECONDS, JOB_SECONDS = 45, 120
# The same for a proposal with a symbolic hint, or for a model without states. The one searches for a certificate and
# the other evaluates the assumptions, both in the interpreter.
WRITER_SECONDS = 1800
# At most this many Lean processes at once, for the library and for parts of a search tree.
WORKERS = min(4, os.cpu_count() or 1)
# Slices and spans stay below 1 GB each, so more of them fit. This leaves some cores alone.
SMALL = max(1, min(12, (os.cpu_count() or 1) * 3 // 4))
# A piece of a symbolic proof can need 2 GB.
HEAVY = max(1, SMALL // 2)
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
UNPROVED = re.compile(r"(Subject|Bound|Part\d*|Leaf\d*|Judge\d*|Verify) failed|no closure: .*", re.S)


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


def compile_module(lean: Path, lib: Path, job: Path, name: str, budget: int | None = None) -> None:
    env = {"LEAN_PATH": str(lib) if job == lib else os.pathsep.join(map(str, (lib, job)))}
    # The library is checked in, so its needs are known. A model's are not.
    memory = 4096 if job == lib else 8192
    cmd = [lean, "-j1", "-s65536", f"-M{memory}", "-DwarningAsError=true", "-o", name + ".olean", name + ".lean"]
    # The budget is CPU time, so that a busy host changes no result. Elapsed time only stops a
    # process that hangs.
    seconds = LIBRARY_SECONDS if job == lib else budget or JOB_SECONDS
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


def registered(source: str, model: str) -> dict[str, str] | None:
    """The registry's row for a source with this SHA-256. It chooses a proof to attempt, and no more."""
    lines = REGISTRY.read_text().splitlines()
    rows = [dict(zip(lines[0].split("\t"), line.split("\t"), strict=True)) for line in lines[1:]]
    found = [row for row in rows if (row["source"], row["model"]) == (source, model)]
    if len(found) > 1:
        raise Refusal("symbolic registry")
    return found[0] if found else None


def attempted(request: dict) -> tuple[dict | None, dict]:
    """What a job reads about its symbolic hint, and the graph of the hint."""
    asked = request.get("symbolic")
    if asked is None:
        return None, {}
    row = registered(asked["source"], request["model"])
    if row is None:
        raise Refusal("no symbolic hint for this source")
    hint = request["model"] if row["hint"] == "-" else row["hint"].split("::")[1]
    options = [] if row["options"] == "-" else row["options"].split()
    return dict(source=asked["source"], model=request["model"], hint=hint, options=options,
                each=int(row["each"])), asked["graph"] or request["graph"]


def digest_of(request: dict) -> str:
    """The digest of a request that did not come as bytes."""
    return sha256(json.dumps(request).encode()).hexdigest()


def stage(job: Path, request: dict, digest: str | None = None) -> dict[str, bytes]:
    attempt, hint_graph = attempted(request)
    inputs = {
        # What a claim about a property says that it answers.
        "request": (digest or digest_of(request)).encode(),
        "graph.json": json.dumps(request["graph"], ensure_ascii=False).encode(),
        "model": request["model"].encode(),
        "limit": str(request["limit"]).encode(),
        "consent": b"yes" if request["consent"] else b"no",
        "hint.json": json.dumps(request.get("hint")).encode(),
        "engine.json": json.dumps(request.get("engine")).encode(),
        "symbolic.json": json.dumps(attempt).encode(),
        "hint_graph.json": json.dumps(hint_graph, ensure_ascii=False).encode(),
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
MAP_BOUND = """theorem bound : BoundR subject model .finite scope mapped := ⟨kernel_rfl%, kernel_rfl%⟩
theorem step_bound : BoundS subject model scope stepped := boundS_of_boundR bound
"""
MAP_CLAIM = """theorem verified : RefineStatementV11.Claim subject model .finite scope% slots% listing% standings%
    (RefineStatementV11.pendingOf subject model .finite ({outcome})) ({outcome}) :=
  RefineStatementV11.claim (coverage := scope) kernel_rfl% ({proof})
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


# A model that binds effects is proved on its normal form, and one that needs copies of generic functions on its
# first-order form. Then the claim about that one becomes one about the source.
SUBJECT = 'def subject : Surface.Graph := inputGraph% "graph.json"\n'
HANDLED = """def origin : Surface.Graph := inputGraph% "graph.json"
def normal : Handle.Normal := normalOf%
def subject : Surface.Graph := normal.graph
"""
LIFT = """def read : Context := contextOf%
theorem in_place : Handle.BoundH origin model sourceCoverage% normal read :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem verified : LanguageStatementV11.Claim origin model
    (.handled bindings% sourceScope% sourceSlots% ({outcome})) :=
  LanguageStatementV11.handled (normal := scope%) (limits := slots%) (pending := pendingOf subject model)
    kernel_rfl% in_place kernel_rfl% inner kernel_rfl%
"""

GENERIC = """def origin : Surface.Graph := inputGraph% "graph.json"
def first_order : Specialize.Normal := genericOf%
def subject : Surface.Graph := first_order.graph
"""
COPIED = """def read : Context := contextOf%
theorem copied : Specialize.BoundG origin model coverageOf% first_order read :=
  ⟨kernel_rfl%, kernel_rfl%, kernel_rfl%⟩
theorem verified : LanguageStatementV11.Claim origin model
    (.generic copies% idle% scope% slots% (pendingOf subject model) ({outcome})) :=
  LanguageStatementV11.generic kernel_rfl% copied kernel_rfl% kernel_rfl% inner
"""


def claimed(plan: dict, outcome: str, proof: str) -> str:
    claim = (JUDGED_CLAIM if plan["temporal"] else MAP_CLAIM if plan["maps"] else
             STEP_CLAIM if plan["steps"] else CLAIM)
    text = claim.format(outcome=outcome, proof=proof)
    if plan.get("handled"):
        text = text.replace("theorem verified", "theorem inner") + LIFT.format(outcome=outcome)
    if plan.get("generic"):
        text = text.replace("theorem verified", "theorem inner") + COPIED.format(outcome=outcome)
    return text


def bounded(plan: dict, plain: str) -> str:
    """The theorem `bound`. `plain` is the one for a model without constraints whose steps are not judged."""
    return (JUDGED_BOUND if plan["temporal"] else MAP_BOUND if plan["maps"] else STEP_BOUND if plan["steps"] else
            BOUND[True] if plan["constrained"] else plain)


def step_bound(plan: dict) -> str:
    """The proof about the model and its steps, for a claim that is about both."""
    return "step_bound" if plan["maps"] else "bound"


def judgements(plan: dict, table: str) -> dict[str, str]:
    """For each property that holds, the theorem that its proof passes. `table` has every reachable state."""
    return {f"Judge{i}": f"""def proof{i} : Proof := proof% "temporal.json" {json.dumps(key)}
theorem judged{i} : proves judging (holdingAt% {i}) {table} proof{i} = true := kernel_rfl%
""" for i, key in enumerate(plan["holding"])}


def safe(plan: dict, proof: str, reached: str) -> str:
    """The claim about a closure that `proof` says is safe. `reached` says that it has every reachable state."""
    if not plan["temporal"]:
        return claimed(plan, ".safe", proof)
    # The properties go before the proof one by one, the last of the source first.
    proof = f"((safeT_nil judged_bound).mpr ({proof}))"
    for i in reversed(range(len(plan["holding"]))):
        proof = f"(holdsT_of judged_bound {proof} {reached} judged{i})"
    return claimed(plan, ".holds holding%", proof)


def closure(plan: dict) -> tuple[str, dict[str, str], str]:
    """A closed state set as a search tree: definitions, one theorem per subtree, and the join."""
    depth = 0
    while (plan["ms"] * KERNEL_RATE / 2 ** depth > PART_SECONDS and plan["states"] > 2 ** (depth + 2)
           and depth < DEPTH):
        depth += 1
    # A model with constraints must also admit each state, and may exclude only sound ones.
    clean, node, check, good, first, proof, step_proof = (
        ("CleanC context", "CleanC.node", "Tree.every (goodC context t)", "goodC context", "startsC context t",
         "safeC bound starts c", "Tree.safeSC bound starts c h") if plan["constrained"] else
        ("Clean context.base", "Clean.node", "clean context.base t", "good context.base",
         "context.base.starts.all t.has", "safeC_of_safe (safe bound starts c)", "Tree.safeS bound rfl starts c h"))
    inner = [at for d in reversed(range(depth)) for at in turns(d)]
    data = "".join(f'def t{at} : Tree := subtree% "cert.json" "{at}"\n' for at in turns(depth))
    data += "".join(f'def v{at} : V := treeroot% "cert.json" "{at}"\n'
                    f"def t{at} : Tree := .node t{at}0 v{at} t{at}1\n" for at in inner)
    data += f"theorem starts : {first} = true := kernel_rfl%\n"
    parts = {f"Part{at}": f"theorem c{at} : {clean} t t{at} := (kernel_rfl% : {check} t{at} = true)\n"
             for at in turns(depth)}
    join = "".join(f"theorem c{at} : {clean} t t{at} := {node} c{at}0 "
                   f"(kernel_rfl% : {good} t v{at} = true) c{at}1\n" for at in inner)
    if plan["steps"]:
        # The same subtrees once more, for the steps out of their states.
        proof = step_proof
        for at in turns(depth):
            parts[f"Part{at}"] += f"theorem h{at} : Held stepped t{at} := (kernel_rfl% : t{at}.every stepped.heldAt = true)\n"
        join += "".join(f"theorem h{at} : Held stepped t{at} := Held.node h{at}0 "
                        f"(kernel_rfl% : stepped.heldAt v{at} = true) h{at}1\n" for at in inner)
    if plan["maps"]:
        # And once more, for the requests at their states and on their raw steps.
        proof = "Tree.safeRC bound starts c h opens m" if plan["constrained"] else "Tree.safeR bound rfl starts c h opens m"
        data += OPENS
        for at in turns(depth):
            parts[f"Part{at}"] += (f"theorem m{at} : Refines mapped t t{at} := "
                                   f"(kernel_rfl% : t{at}.every (goodR mapped t) = true)\n")
        join += "".join(f"theorem m{at} : Refines mapped t t{at} := Refines.node m{at}0 "
                        f"(kernel_rfl% : goodR mapped t v{at} = true) m{at}1\n" for at in inner)
    if plan["temporal"]:
        judges = judgements(plan, "t")
        if depth:
            parts |= judges
        else:
            parts["Part"] += "".join(judges.values())
    return data, parts, join + safe(plan, proof, "(reached_mem starts c)")


def slices(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A closure whose successors have known slots: modules by name, with what each one needs."""
    depth, paths, held = plan["depth"], turns(plan["depth"]), plan["constrained"]
    verb, space, of = ("slicec", "FastC", "context") if held else ("slice", "Fast", "program")
    joins = "".join(f"theorem c_{at} : {space}.Covered {of} t_ t_{at} := "
                    f"{space}.Covered.node c_{at}0 s_{at} c_{at}1\n"
                    for d in reversed(range(depth)) for at in turns(d))
    first, whole = (("FastC.starts context t_", "FastC.safe bound starts c_") if held else
                    ("Fast.hits t_ program.starts", "safeC_of_safe (Fast.safe bound starts c_)"))
    table, bound, steady = 'table "cert.json"\n', bounded(plan, FAST), lambda at: ""
    if plan["steps"]:
        joins += "".join(f"theorem h_{at} : Held stepped t_{at} := Held.node h_{at}0 r_{at} h_{at}1\n"
                         for d in reversed(range(depth)) for at in turns(d))
        whole = "FastC.safeS bound starts c_ h_" if held else "Fast.safeS bound rfl starts c_ h_"
        steady = lambda at: f'heldslice "{at}"\n'  # noqa: E731
    if plan["maps"]:
        joins += "".join(f"theorem m_{at} : Refines mapped t_ t_{at} := Refines.node m_{at}0 n_{at} m_{at}1\n"
                         for d in reversed(range(depth)) for at in turns(d)) + OPENS
        whole = "FastC.safeR bound starts c_ h_ opens m_" if held else "Fast.safeR bound rfl starts c_ h_ opens m_"
        steady = lambda at: f'heldslice "{at}"\nmapslice "{at}"\n'  # noqa: E731
    proof = (joins + f'theorem starts : {first} (starts% "starts.json") = true := kernel_rfl%\n' +
             safe(plan, whole, "(Fast.reached starts c_)"))
    judges = judgements(plan, "t_")
    if depth == 0:
        return {"Verify": (set(), table + bound + f'{verb} "slots_.json" ""\n' + steady("") +
                           "".join(judges.values()) + proof)}
    count = min(SMALL, len(paths))
    firsts = [i * len(paths) // count for i in range(count + 1)]
    modules = {"Subject": (set(), table), "Bound": ({"Subject"}, bound)}
    for i, (a, b) in enumerate(zip(firsts, firsts[1:])):
        modules[f"Slots{i}"] = (set(), f"run_cmd do Select.slots {depth} {a} {b - a}\n")
        for at in paths[a:b]:
            modules[f"Part{at}"] = ({"Subject", f"Slots{i}"}, f'{verb} "slots_{at}.json" "{at}"\n' + steady(at))
    modules |= {name: ({"Subject"}, body) for name, body in judges.items()}
    modules["Verify"] = ({"Bound", *judges} | {f"Part{at}" for at in paths}, proof)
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
SYM_BOUND = """theorem properties : AroundS subject model judged := fun _ => kernel_rfl%
theorem numbers : numbered 0 judged.setting.names judged.preds = some judged.properties := kernel_rfl%
theorem first_judged : startRest judged.states judged.place judgedPick = true := kernel_rfl%
"""


def symbolic(plan: dict, cert: dict, each: int) -> dict[str, tuple[set[str], str]]:
    """A proof that lists no state: the source around its starts, then the pieces of the two checks, and of
    two more if the claim covers step properties. `cert` says where to cut. The joins hold only if the
    pieces cover everything."""
    modules = {"Subject": (set(), ""), "Bound": ({"Subject"}, """theorem around : AroundC subject model context place :=
  aroundC asked kernel_rfl% fun _ => kernel_rfl%
theorem same_scope : context.base.scope = scope := kernel_rfl%
theorem first_start : startRest context place pick = true := kernel_rfl%
""" + (SYM_BOUND if plan["steps"] else ""))}

    def theorems(name: str, claims: list[str]) -> list[str]:
        texts = [f"theorem {name}{i} : {claim} = true := kernel_rfl%\n" for i, claim in enumerate(claims)]
        for i in range(0, len(texts), each):
            modules[f"Part{len(modules) - 2}"] = ({"Subject"}, "".join(texts[i:i + each]))
        return [f"{name}{i}" for i in range(len(texts))]

    def frames(name: str, of: str, ranges: list) -> str:
        names = theorems(name, [f"decided (tables context.base.prog hint) {of} {a:d} {b:d}" for a, b in ranges])
        return neighbours("decided_join", names) if names else "kernel_rfl%"

    def pieces(name: str, run: str, args: str, ranges: list) -> str:
        """Ranges of groups, each with ranges of parts."""
        names = iter(theorems(name, [f"{run} {args} {a:d} {b:d} {p:d} {q:d}"
                                     for a, (b, parts) in ranges for p, q in parts]))
        return neighbours(f"{run}_groups", [neighbours(f"{run}_parts", [next(names) for _ in parts])
                                            for _, (_, parts) in ranges])

    begun = (frames("startframe", "startFrames", cert["startFrameParts"]),
             pieces("first", "startRun", "context hint place startFrames start startSubs", cert["startParts"]))
    done = (frames("frame", "step.frames", cert["frameParts"]),
            pieces("own", "stepOwn", "context hint step", cert["ownParts"]),
            pieces("step", "stepRun", "context hint step", cert["stepParts"]))
    stepped, proof = "", "Sym.safe hint around same_scope starts steps"
    if plan["steps"]:
        # `init` must run through on the table of the properties too. Then every step out of the invariant.
        begun_too = pieces("judge", "startRun", "judged.states anything judged.place [] judgedStart judgedSubs",
                           cert["tableParts"])
        kept = pieces("edge", "edgeRun", "context hint judged.properties edges", cert["edgeParts"])
        stepped = f"""theorem judged_starts : startCheck judged.states anything judged.place [] judgedStart judgedPick judgedSubs = true :=
  startCheck_of first_judged (k := 0) kernel_rfl% {begun_too} kernel_rfl%
theorem kept : edgeCheck context hint judged.properties edges = true := edgeCheck_of {kept} kernel_rfl%
"""
        proof = "Sym.safeS hint around same_scope starts steps anything properties numbers judged_starts rfl kept"
    modules["Verify"] = (modules.keys() - {"Subject"}, f"""
theorem starts : startCheck context hint place startFrames start pick startSubs = true :=
  startCheck_of first_start (k := {len(cert["startFrames"])}) {" ".join(begun)} kernel_rfl%
theorem steps : stepCheck context hint step = true :=
  stepCheck_of (k := {len(cert["step"][1])}) {" ".join(done)} kernel_rfl%
""" + stepped + claimed(plan, ".safe", proof))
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
""" + bounded(plan, "") + claimed(plan, ".refinementViolation trace failure", "violationR bound kernel_rfl%"))}


def failed_property(plan: dict) -> dict[str, tuple[set[str], str]]:
    """A fair behavior that ends in a loop and breaks a property. It needs no closed set of states, and says nothing of
    the states elsewhere. Again no other statement fits."""
    return {"Verify": (set(), "def looping : Loop V := failingOn%\n" + bounded(plan, "") + claimed(
        plan, ".refuted failingAt% looping", "violationT judged_bound kernel_rfl%"))}


def assumptions(plan: dict) -> dict[str, tuple[set[str], str]]:
    """The leaves in files that take about as long as each other, and the join of all that the outcome needs."""
    cuts, spent = [0], 0
    for i, micros in enumerate(plan["micros"]):
        if spent and spent + micros > LEAF_MICROS:
            cuts.append(i)
            spent = 0
        spent += micros
    cuts.append(len(plan["micros"]))
    modules = {f"Leaf{k}": ({"Subject"}, f"leaves% {first} {last}\n")
               for k, (first, last) in enumerate(zip(cuts, cuts[1:]))}
    count, kind = plan["answers"], plan["outcome"]
    text = "".join(f"theorem answer{i} : comesTo% {i} := answered% {i}\n" for i in range(count))
    # Those before the last are true, whatever the outcome.
    before = "AssumeContext.BeforeU.none"
    for i in range(count if kind == "checked" else count - 1):
        before = f"({before}.next (AssumeContext.atU_of rfl answer{i} rfl))"
    result = (f"checkedU same rfl {before}" if kind == "checked" else
              f"{'failsU' if kind == 'false' else 'faultsU'} same {before} (AssumeContext.atU_of rfl answer{count - 1} rfl)")
    modules["Verify"] = (set(modules), f"""{text}theorem result : AssumeU subject model assumeOutcome% := {result}
theorem verified : AssumeStatementV11.Claim subject model assumptions% uncovered% assumeOutcome% :=
  AssumeStatementV11.claimU same kernel_rfl% result
""")
    return modules


def prove(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> None:
    """Compile Verify. The plan only decides how to divide the kernel's work."""
    def emit(name: str, text: str) -> None:
        inputs[name + ".lean"] = text.encode()
        (job / (name + ".lean")).write_bytes(inputs[name + ".lean"])

    plan = json.loads((job / "plan.json").read_bytes())
    wrap = lambda body: f"{HEAD}{body}end Job\n"  # noqa: E731
    if plan["route"] == "assumptions":
        emit("Subject", (HERE / "AssumeSubject.lean").read_text())
        modules = assumptions(plan)
        for name, (needs, body) in modules.items():
            emit(name, "".join(f"import {need}\n" for need in sorted(needs)) + wrap(body))
        return schedule({"Subject": set(), **{name: needs for name, (needs, _) in modules.items()}},
                        lambda name: compile_module(lean, lib, job, name), HEAVY)
    subject = (HERE / "Subject.lean").read_text()
    if plan["handled"] or plan["generic"]:
        if subject.count(SUBJECT) != 1:
            raise Refusal("subject template")
        subject = subject.replace(SUBJECT, HANDLED if plan["handled"] else GENERIC)
    whole = "def context : Context := contextOf%\n"
    if subject.count(whole) != 1:
        raise Refusal("subject template")
    if plan["steps"]:
        subject = subject.replace(whole, whole + STEPPED + (MAPPED if plan["maps"] else "") +
                                  (JUDGING if plan["temporal"] else ""))
    if plan["route"] != "whole":
        opened, workers = "", SMALL
        if plan["route"] == "symbolic":
            each = json.loads(inputs["symbolic.json"])["each"]
            modules = symbolic(plan, json.loads((job / "sym.json").read_bytes()), each)
            subject = (HERE / "SymSubject.lean").read_text()
            if subject.count(SYM_HINT) != 1:
                raise Refusal("subject template")
            if plan["steps"]:
                subject = subject.replace(SYM_HINT, SYM_STEPPED)
            opened, workers = "open F0.V11.Sym F0.V11.Loads\n", HEAVY
        else:
            modules = (slices(plan) if plan["route"].startswith("slots") else
                       edge(plan) if plan["route"] == "edge" else
                       failed_map(plan) if plan["route"] == "map" else
                       failed_property(plan) if plan["route"] == "lasso" else spans(plan))
            # `V11Slice`, `V11StepFast` and `V11RefineFast` write their terms about constants of these names. No constraints
            # and no judged steps, no context.
            named = ("def _root_.context : Context := contextOf%\n" if plan["constrained"] else
                     "def _root_.program : Program := programOf%\n")
            if plan["steps"] and not plan["constrained"]:
                named += "def context : Context := ⟨program, []⟩\n"
            subject = subject.replace(whole, named).replace("def stepped", "def _root_.stepped")
            subject = subject.replace("def mapped", "def _root_.mapped")
        for name, (needs, body) in modules.items():
            if name.startswith("Slots"):
                emit(name, "import Select\n" + body)
                continue
            # The first module holds the inputs. The others import what they need of the rest.
            head = "".join(f"import {need}\n" for need in sorted(needs) if not need.startswith("Slots"))
            emit(name, (head or subject) + wrap(opened + body))
        return schedule({name: needs for name, (needs, _) in modules.items()},
                        lambda name: compile_module(lean, lib, job, name), workers)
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


def listed(inputs: dict[str, bytes]) -> bool:
    """Whether the registry has a symbolic hint for the source of this job, read once more."""
    attempt = json.loads(inputs["symbolic.json"])
    return attempt is not None and registered(attempt["source"], inputs["model"].decode()) is not None


def assumed(packet: dict, inputs: dict[str, bytes], scope: dict) -> dict:
    """The result for a model without states. It is about no state, so it has no scope and is never full."""
    if packet["semantics"] != "v1.1":
        raise Refusal("unknown semantics")
    if packet["model"] != inputs["model"].decode() or scope != dict(omitted=packet["omitted"], constraints=[], pending=[]):
        raise Refusal("selection drift")
    if packet["omitted"] and inputs["consent"] != b"yes":
        raise Refusal("projection consent required")
    result = dict(semantics=packet["semantics"], assumptions=packet["assumptions"], omitted=packet["omitted"])
    if packet["outcome"] == "checked":
        return dict(result, status="assumptions-checked")
    return dict(result, status="assumptions-refuted", failure=packet["outcome"])


def inspect_job(lean: Path, lib: Path, job: Path, inputs: dict[str, bytes]) -> dict:
    compile_module(lean, lib, job, "Audit")
    raw = (job / "audited.json").read_bytes()
    if raw != (job / "packet.json").read_bytes() or any(
            (job / name).read_bytes() != data for name, data in inputs.items()):
        raise Refusal("evidence drift")
    packet = json.loads(raw)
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
            and listed(inputs)):
        engine = "induction"
    else:
        raise Refusal("strategy mismatch")
    result = dict(engine=engine, semantics=packet["semantics"], scope=scope)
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
    if packet["temporal"] is not None:
        # Every property with what became of it, for this request and no other.
        if packet["temporal"]["request"] != inputs["request"].decode():
            raise Refusal("stale temporal receipt")
        result["temporal"] = {k: v for k, v in packet["temporal"].items() if v is not None}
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


def check(request: dict, digest: str | None = None) -> dict:
    lean = compiler()
    lib = library(lean)
    result = attempt(lean, lib, request, digest)
    found = request.get("engine")
    if (request.get("hint") is None and isinstance(found, dict) and found.get("temporal") is not None
            and unproved(result, ("resource timeout", "resource limit"))):
        # A claim that leaves every property open may still have a proof. It gives no credit for any of them.
        request = dict(request, engine={k: v for k, v in found.items() if k != "temporal"})
        result = attempt(lean, lib, request, digest)
    # What the engine proposed is only a shortcut. Without a proof Lean searches as if there were none.
    if request.get("hint") is None and request.get("engine") is not None and unproved(result):
        return attempt(lean, lib, dict(request, engine=None), digest)
    return result


def attempt(lean: Path, lib: Path, request: dict, digest: str | None = None) -> dict:
    with tempfile.TemporaryDirectory() as directory:
        job = Path(directory)
        inputs = stage(job, request, digest)
        try:
            long = request.get("symbolic") or request.get("stateless")
            compile_module(lean, lib, job, "Propose", WRITER_SECONDS if long else None)
            prove(lean, lib, job, inputs)
            return inspect_job(lean, lib, job, inputs)
        except subprocess.TimeoutExpired:
            scope = scope_at(job) if (job / "scope.json").exists() else None
            return dict(status="unverified", reason="resource timeout", scope=scope)
        except Refusal as error:
            reason = (job / "refusal").read_text() if (job / "refusal").exists() else str(error)
            if (job / "sym.json").exists() and UNPROVED.fullmatch(reason):
                reason = f"no symbolic proof: {reason}"
            if request.get("hint") is not None and UNPROVED.fullmatch(reason):
                reason = "hint rejected: no proof"
            scope = scope_at(job) if (job / "scope.json").exists() else None
            return dict(status="unverified", reason=reason, scope=scope)


def main() -> None:
    try:
        raw = sys.stdin.buffer.read()
        result = check(json.loads(raw), sha256(raw).hexdigest())
    except Refusal as error:
        result = dict(status="unverified", reason=str(error))
    except subprocess.TimeoutExpired:
        result = dict(status="unverified", reason="resource timeout")
    except (OSError, ValueError, KeyError, TypeError, subprocess.CalledProcessError):
        result = dict(status="unverified", reason="checker unavailable or malformed evidence")
    print(json.dumps(result))


if __name__ == "__main__":
    main()
