"""Prove one result about a model for every value of a number that it fixes.

    python3 -B number.py BUILD OUT LEAN DUMP [--engine SPOCK] [FILE::MODEL CONSTANT=LO..HI]

BUILD holds the library that `just build` makes, OUT must not exist yet, LEAN is stock Lean 4.37.0, and DUMP is surface_ast_dump. The
last two arguments name a source, a model of it, the constant that varies and its allowed values. Nothing else about a
model is given to Lean. The source is not changed: the constant and its values are parts of the claim, which is a
`NumberStatementV11.NumberClaim`.

The invariant is the list that the source calls `inductive`. `NumberHint` looks for a certificate under one policy, and the kernel decides.
A request ends as `safe`, as `violation` with one trace that is a function of the number, or as `open`. Then nothing is proved.
With an engine, that trace is compared to the one that the engine reports at several of the numbers.

Without a request, every row of targets.tsv runs and has to end as it says and to omit no more, and then the controls: changed sources, invariants and
domains have to be refused, by the search and by the kernel.
"""
import csv
import hashlib
import json
import os
import re
import subprocess
import sys
import time
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "v11_sym/auto"))
from guards import projected  # noqa: E402
from syntax import extended, fresh, taken  # noqa: E402

FRONTEND, ROOT = HERE.parent, HERE.parents[4]
FAMILY = "WideAbstract FamilyReader FamilyLoad FamilyEval FamilyBridge FamilyStatementV11 FamilyRead CountReader CountStatementV11 CountEval CountRead"
MODULES = ["NumberStatementV11", *FAMILY.split(), *("NumberLift NumberType NumberPair NumberSafe NumberLoss NumberLoad NumberRead NumberStep "
                                                    "NumberCount NumberHint").split()]
AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
SECONDS, MEMORY = 600, 8000  # CPU seconds and MB for one request, as in v11_sym/auto/policy.py
TOP = 2**63 - 1
# Lean's own limit on heartbeats holds for every module here.
HEADER = """import NumberCount
import SymRead
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Number SourceStatementV11 NumberStatementV11
"""
CERTIFICATES = {
    "safe": {"hint": "Hint", "startFrames": "List Frame", "start": "List StartPiece", "step": "StepCert"},
    "steps": {"table": "List StartPiece", "edges": "EdgeCert"},
    "violation": {"trace": "List Sv", "failure": "SourceSem.Failure", "cases": "Case Unit"},
}
KINDS = {0: "step_fault", 2: "invariant", 3: "deadlock"}  # what the engine calls a failure, by its place in the type


def need(ok: bool, what: str) -> None:
    if not ok:
        raise SystemExit(what)


@dataclass(frozen=True)
class Request:
    source: Path  # from the root of the repository, or absolute
    model: str
    constant: str
    lo: int
    hi: int

    @classmethod
    def read(cls, target: str, domain: str) -> "Request":
        source, _, model = target.partition("::")
        found = re.fullmatch(r"(\w+)=(-?\d+)\.\.(-?\d+)", domain)
        need(bool(re.fullmatch(r"\w+", model)) and found is not None, "a request is FILE::MODEL CONSTANT=LO..HI")
        return cls(Path(source), model, found[1], int(found[2]), int(found[3]))

    def __str__(self) -> str:
        return f"{self.source}::{self.model} {self.constant}={self.lo}..{self.hi}"


@dataclass
class Run:
    code: int
    log: str
    cpu: float
    peak: float


@dataclass
class Result:
    outcome: str
    said: str
    cert: dict = field(default_factory=dict)
    omitted: str = "-"
    derived: int = 0  # how many predicates of the invariant come from `init`, and not from the author
    cpu: float = 0.0
    peak: float = 0.0
    binder_gap: bool = False  # writer exit 4: readC refused a number in this interval


class Lab:
    def __init__(self, build: Path, out: Path, lean: Path, dump: Path) -> None:
        self.build, self.out, self.lean, self.dump = build, out, lean, dump
        self.lib = out / "lib"
        self.lib.mkdir(parents=True)

    def process(self, arguments: list, cwd: Path, log: Path, more: str = "") -> Run:
        """One Lean process, with its CPU seconds and its peak in MB."""
        path = os.pathsep.join(filter(None, [str(self.build / "lib"), str(self.lib), more]))
        with log.open("wb") as f:
            child = subprocess.Popen([self.lean, *arguments], cwd=cwd, env=dict(os.environ, LEAN_PATH=path), stdout=f,
                                     stderr=subprocess.STDOUT)
            _, status, used = os.wait4(child.pid, 0)
            child.returncode = os.waitstatus_to_exitcode(status)
        peak = used.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
        return Run(child.returncode, log.read_text(), used.ru_utime + used.ru_stime, peak)

    def compile(self, name: str, text: str, where: Path, olean: Path | None = None) -> Run:
        (where / f"{name}.lean").write_text(text)
        extra = ["-o", olean] if olean else []
        return self.process(["-j1", "-s65536", f"-M{MEMORY}", "-DwarningAsError=true", *extra, f"{name}.lean"], where,
                            where / f"{name}.log", str(where))

    def library(self) -> None:
        for module in MODULES:
            home = HERE if (HERE / f"{module}.lean").exists() else FRONTEND / "v11_family"
            text = (home / f"{module}.lean").read_text()
            run = self.compile(module, text, self.out, self.lib / f"{module}.olean")
            need(run.code == 0 and not run.log.strip(), f"{module}\n{run.log[:4000]}")
            print(f"compiled {module} {run.cpu:.1f} CPU s {run.peak:.0f} MB", flush=True)
        (self.out / "write.lean").write_text("import NumberHint\ndef main := F0.V11.Number.Make.main\n")

    def attempt(self, name: str, request: Request, *, graph: bytes | None = None, binding: str = "") -> Result:
        """Look for a certificate, have the kernel check it, and audit what it proves."""
        work = self.out / name
        work.mkdir()
        if graph is None:
            graph = subprocess.check_output([self.dump, request.source], cwd=ROOT, timeout=60)
        (work / "graph.json").write_bytes(graph)
        wrote = self.process(["-s65536", "--run", self.out / "write.lean", "graph.json", request.model, request.constant,
                              str(request.lo), str(request.hi), "cert.json", *required(work, request.model)], work, work / "write.log")
        if wrote.code:
            return Result("open", wrote.log.strip(), cpu=wrote.cpu, peak=wrote.peak, binder_gap=wrote.code == 4)
        cert = json.loads((work / "cert.json").read_text())
        counted, spent = "edges" in cert, 0.0
        proof = self.compile("Proof", proof_of(request, cert["outcome"], counted), work, work / "Proof.olean")
        if counted and proof.code:
            # The certificate is also one for the claim without the step properties, if no type ends at the number.
            (work / "Counted.log").write_text(proof.log)
            print(f"without the step properties: {proof.log[:200]}", flush=True)
            counted, spent = False, proof.cpu
            proof = self.compile("Proof", proof_of(request, cert["outcome"]), work, work / "Proof.olean")
        need(proof.code == 0, f"{request}: the kernel refuses the certificate\n{proof.log[:4000]}")
        statement = counted_audit(request, cert, proof.log) if counted else audit_of(request, cert)
        audit = self.compile("Audit", statement + binding, work)
        found = re.search(r"'result' depends on axioms: \[(.*?)\]", audit.log, re.S)
        need(audit.code == 0 and found is not None and set(re.split(r",\s*", found[1])) <= AXIOMS, f"{request}: audit\n{audit.log[:4000]}")
        runs = (wrote, proof, audit)
        result = Result(cert["outcome"], wrote.log.strip(), cert, " ".join(re.findall(r'\("?(\w+)"?, \d+\)', audit.log)) or "-",
                        len(cert.get("derived", [])), spent + sum(r.cpu for r in runs), max(r.peak for r in runs))
        need(result.cpu <= SECONDS and result.peak <= MEMORY, f"{request}: {result.cpu:.0f} CPU s, {result.peak:.0f} MB")
        return result

    def replay(self, name: str, request: Request, cert: dict, engine: Path) -> list[int]:
        """The engine's own trace at some of the numbers is the trace of the claim there."""
        work = self.out / name
        source = (ROOT / request.source).read_bytes()
        lo, hi = cert["place"]
        need(source[lo:hi].strip().isdigit(), f"{request}: the value is not in the entry file")
        own = int(source[lo:hi])
        numbers = sorted({n for n in (request.lo, request.lo + 1, own, (request.lo + request.hi) // 2, request.hi)
                          if request.lo <= n <= request.hi})
        for n in numbers:
            (work / f"at_{n}.spock").write_bytes(source[:lo] + str(n).encode() + source[hi:])
            run = subprocess.run([engine, "check", f"at_{n}.spock", "--model", request.model, "--json", "--no-cache"], cwd=work,
                                 capture_output=True, text=True, timeout=120)
            need(run.returncode in (0, 1) and run.stdout.startswith("{"), f"{request}: engine\n{run.stdout}{run.stderr}")
            kind = json.loads(run.stdout)["outcome"]["kind"]
            need(kind == KINDS[cert["failure"][0]], f"{request}: the engine reports {kind} at {n}")
            (work / f"at_{n}.json").write_text(run.stdout)
        run = self.compile("Replay", f"""import Proof
import NumberHint
#eval F0.V11.Number.Make.replayed "graph.json" "{request.model}" trace [{', '.join(map(str, numbers))}]
""", work)
        need(run.code == 0, f"{request}: replay\n{run.log[:2000]}")
        return numbers


def required(work: Path, model: str) -> list[str]:
    """What `init` requires of its choices, as the invariants of one more model in a copy of the graph. The search may try them, and the kernel
    decides. The claim is about the graph as it is."""
    graph: dict[str, Any] = json.loads((work / "graph.json").read_text())
    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    models = {i["Model"]["name"]["text"]: i["Model"] for i in entry["ast"]["items"] if "Model" in i}
    at: str | None = model
    while at in models:
        here = models.pop(at)
        for e in here["entries"]:
            value = e["Set"]["value"]["kind"] if "Set" in e and e["Set"]["key"]["text"] == "init" else None
            if value is None:
                continue
            path = [s["text"] for s in value["Path"]["segments"]] if isinstance(value, dict) and "Path" in value else []
            found = projected(graph, (path[0], path[1])) if len(path) == 2 else []
            if not found:
                return []
            used = taken(graph)
            name = fresh("required", used)
            (work / "required.json").write_text(json.dumps(extended(graph, model, name, path[0], found, used)))
            return ["required.json", name]
        at = here["base"]["text"] if here["base"] else None
    return []


def statement(request: Request, outcome: str, graph: str = "r.graph", owner: str = "r.owner") -> str:
    says = "fun _ => .safe" if outcome == "safe" else "fun n => .violation (statesAt trace n) failure"
    return (f'NumberClaim {graph} "{request.model}" {owner} "{request.constant}" {request.lo} {request.hi} r.scope [] '
            f'(pendingOf r.graph "{request.model}") {says}')


def quoted(kinds: dict[str, str]) -> str:
    return "".join(f'def {key} : {kind} := sym% "cert.json" "{key}"\n' for key, kind in kinds.items())


def proof_of(request: Request, outcome: str, counted: bool = False) -> str:
    """The whole proof. It is the same text for every model but for the request."""
    data = quoted(CERTIFICATES[outcome])
    if counted:
        what = f'r "graph.json" "{request.model}" "{request.constant}" {request.lo} {request.hi}'
        return HEADER + f"""count_read {what}
count_lift {what}
{data}{quoted(CERTIFICATES["steps"])}noncomputable def judged : Hint := {{ hint with steps := r.table.judging.prog }}
theorem shaped : (r.lifted.shaped && (r.table.shaped && r.table.judges r.properties)) = true := kernel_rfl%
theorem starts : Number.startChecks r.lifted judged {request.hi} startFrames {request.lo} start = true := kernel_rfl%
theorem steps : stepCheck r.lifted.wrapped judged step = true := kernel_rfl%
theorem tabled : Number.startChecks r.table anything {request.hi} [] {request.lo} table = true := kernel_rfl%
theorem followed : edgeCheck r.lifted.wrapped judged (r.table.overPairs r.properties) edges = true := kernel_rfl%
theorem safe : ∀ n, {request.lo} ≤ n → n ≤ {request.hi} → Count.SafeFor r.context r.start n :=
  safe_for r.matched shaped starts steps tabled rfl followed
theorem result : type_of% (r.claimed safe) := r.claimed safe
#check @r.claimed
"""
    shared = "domain r.owned r.once r.reads r.lifts r.described covers shaped rfl assumed"
    if outcome == "safe":
        body = f"""theorem starts : Number.startChecks r.lifted hint {request.hi} startFrames {request.lo} start = true := kernel_rfl%
theorem steps : stepCheck r.lifted.wrapped hint step = true := kernel_rfl%
theorem result : {statement(request, outcome)} :=
  safe_claim {shared} starts steps
"""
    else:
        body = f"""theorem lost : lossCheck r.lifted {request.lo} {request.hi} trace failure cases = true := kernel_rfl%
theorem result : {statement(request, outcome)} :=
  loss_claim {shared} lost
"""
    return HEADER + f"""number_read r "graph.json" "{request.model}" "{request.constant}" {request.lo} {request.hi}
theorem domain : domainOk {request.lo} {request.hi} = true := kernel_rfl%
theorem shaped : r.lifted.shaped = true := kernel_rfl%
theorem covers : r.lifted.base.scope = r.coverage := kernel_rfl%
theorem assumed : r.lifted.assumed {request.lo} {request.hi} = true := kernel_rfl%
{data}{body}"""


def audit_of(request: Request, cert: dict) -> str:
    graph = '(inputGraph% "graph.json")'
    return f"""import Proof
import CanonicalQuote
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Number SourceStatementV11 NumberStatementV11
example : r.graph = {graph} := rfl
example : {statement(request, cert["outcome"], graph, json.dumps(cert["owner"]))} := result
#print r.scope
#print axioms result
"""


def counted_audit(request: Request, cert: dict, log: str) -> str:
    """The claim with the step properties, written here and not by the command, which only says what is left out of it."""
    graph = '(inputGraph% "graph.json")'
    claim = log.partition("CountClaim")[2]
    deadlock = re.search(r"(true|false)\s*$", claim)
    need(deadlock is not None, f"{request}: another claim\n{log[:2000]}")
    omitted = [f'("{key}", {place})' for key, place in re.findall(r'\("(\w+)", (\d+)\)', claim)]
    scope = f"(.Projected {omitted[0]} [{', '.join(omitted[1:])}])" if omitted else ".Full"
    listed = re.search(r"position := (\d+),\s*names := \[(.*?)\]", claim, re.S)
    steps = f"(some ⟨{listed[1]}, [{listed[2]}]⟩)" if listed else "none"
    rest = f'{scope} [] {steps} (pendingOf {graph} "{request.model}")'
    own = re.search(r"with (\d+) in the source", log)
    source = f"""example : StepStatementV11.Claim {graph} "{request.model}" {rest} .safe :=
  CountStatementV11.at_source result r.once (by decide) (by decide)
""" if own else ""
    return f"""import Proof
import CanonicalQuote
set_option maxRecDepth 65536
open F0.V11 F0.V11.Sym F0.V11.Number SourceStatementV11 NumberStatementV11
example : r.graph = {graph} := rfl
example : CountStatementV11.CountClaim {graph} "{request.model}" {json.dumps(cert["owner"])} "{request.constant}" {request.lo} {request.hi}
    {rest} {deadlock[1]} := result
{source}def omitted : List (String × Nat) := [{', '.join(omitted)}]
#print omitted
#print axioms result
"""


STOCK, MUSEUM = Path("spock/examples/stock_ledger.spock"), Path("spock/examples/museum_capacity.spock")
MOST = 2**62 - 1  # beans: with one more, the guard of `init` adds two numbers whose sum is no Int
BEANS = Request(Path("spock/specs/coffee_can.spock"), "hundred_beans", "MAX_BEAN_COUNT", 1, MOST)
WHOLE = Request(STOCK, "conserved", "STOCK", 0, TOP)
LOST = Request(STOCK, "lost_unit", "STOCK", 1, TOP)
TICKETS = Request(MUSEUM, "ticketed_entry", "CAPACITY", 1, TOP)


TWIN = """const STOCK: Int;

struct Twin { left: Int }

impl Twin {
    action init() -> Twin { Twin { left: STOCK } }
    action next(self) -> Twin { self }
}

model lost_unit {
    const STOCK = 2;
    init = Twin::init;
    next = Twin::next;
    deadlock = false;
}
"""


def changed(lab: Lab, name: str, request: Request, old: str, new: str) -> Request:
    text = (ROOT / request.source).read_text()
    need(text.count(old) == 1, f"{name}: the source has moved")
    path = lab.out / f"{name}.spock"
    path.write_text(text.replace(old, new))
    return Request(path, request.model, request.constant, request.lo, request.hi)


def recursion_controls(lab: Lab) -> None:
    """A recursive initializer may be valid for some arguments and miss its base for others."""
    source = lab.out / "Recursive.spock"
    source.write_text(TWIN.replace("struct Twin", """fn descend(n: Int) -> Set<Int> {
    if n == 2 { {n} } else { descend(n - 2) }
}

struct Twin""").replace("Twin { left: STOCK }", "any x in descend(STOCK) { Twin { left: x } }"))
    for start in (0, 5):
        bad = lab.attempt(f"miss{start}", Request(source, "lost_unit", "STOCK", start, TOP))
        need(bad.outcome == "open" and f"init at STOCK={start}:" in bad.said and "cannot reach base 2" in bad.said,
             f"unreachable recursion base at {start}: {bad.said[:300]}")
    # Keep the recursive argument concrete while the model's separate stock varies.
    finite = changed(lab, "Finite", Request(source, "lost_unit", "STOCK", 0, TOP),
                     "descend(STOCK) { Twin { left: x }", "descend(6) { Twin { left: STOCK }")
    good = lab.attempt("reachesBase", finite)
    need(good.outcome == "safe", f"recursion reaches its base after two calls: {good.said[:300]}")


def binder_controls(lab: Lab) -> None:
    """The same oversized probe can rule out a full interval but not a smaller one."""
    source = Path("spock/specs/barrier.spock")
    wide = lab.attempt("wideBinder", Request(source, "six", "N", 1, TOP))
    need(wide.outcome == "open" and "binder budget at N=" in wide.said and wide.binder_gap,
         f"missing in-domain reader refusal: {wide.said}")
    small = lab.attempt("smallBinder", Request(source, "six", "N", 1, 16777216))
    need(small.outcome == "open" and not small.binder_gap,
         f"an out-of-domain probe blocked the count proof: {small.said}")


def trace_controls(lab: Lab) -> None:
    """A nonlinear sibling of a failing state need not occur in its proof."""
    source = lab.out / "Branch.spock"
    source.write_text("""const N: Int;
struct State { x: Int, n: Int }

impl State {
    action init() -> State { State { x: 0, n: N } }
    action next(self) -> State {
        if self.x == 0 {
            any { Self { ..self, x: 1 }, Self { ..self, x: 2 } }
        } else {
            if self.x == 1 { Self { ..self, x: self.n * self.n } } else { self }
        }
    }
    fn ok(self) -> Bool { self.x != 2 || self.n == 0 }
}

model branch {
    const N = 3;
    init = State::init;
    next = State::next;
    invariants = [State::ok];
}
""")
    loss = lab.attempt("sibling", Request(source, "branch", "N", 1, 1000))
    need(loss.outcome == "violation" and loss.cert["length"] == 2, f"missed the direct loss: {loss.said}")
    mixed = lab.attempt("mixed", Request(source, "branch", "N", 0, 1000))
    need(mixed.outcome == "open", f"a sample became a uniform result: {mixed.outcome}")


def liveness_controls(lab: Lab) -> None:
    """A state where an action faults is not a deadlock. A state where every action is off is one."""
    source = lab.out / "Liveness.spock"
    source.write_text("""const N: Int;
struct State { x: Int }

impl State {
    action init() -> State { State { x: 0 } }
    action low(self) -> State { require self.x <= 0; self }
    action high(self) -> State { require self.x > 0; require self.x + N > 0; self }
    action next(self) -> State { any { self.low(), self.high() } }
    action wait(self) -> State { require self.x >= N; self }
}

model faulting {
    const N = 1;
    init = State::init;
    next = State::next;
}

model stuck {
    const N = 1;
    init = State::init;
    next = State::wait;
}
""")
    # Some state has no successor, but only because `x + N` overflows there.
    faulting = lab.attempt("faulting", Request(source, "faulting", "N", 1, TOP))
    need(faulting.outcome == "open" and "no proof of safety: a guard faults in the step obligation" in faulting.said
         and "a deadlock" not in faulting.said, f"a faulting state: {faulting.outcome}\n{faulting.said}")
    print("refused  a state where an action faults: as a fault", flush=True)
    # `init` reaches a state where the only guard is false, for every N.
    stuck = lab.attempt("stuck", Request(source, "stuck", "N", 1, TOP))
    need(stuck.outcome == "violation" and KINDS[stuck.cert["failure"][0]] == "deadlock"
         and "no proof of safety: a deadlock" in stuck.said, f"a deadlock: {stuck.outcome}\n{stuck.said}")
    print("violation  a state where every action is off: a deadlock", flush=True)


def controls(lab: Lab) -> None:
    """What must not be proved. First by the search, and then by the kernel, which is given a good certificate for something else."""
    trace_controls(lab)
    liveness_controls(lab)
    binder_controls(lab)
    recursion_controls(lab)
    wide = {"a loss from 0": Request(STOCK, "lost_unit", "STOCK", 0, TOP),
            "no place at all": Request(MUSEUM, "ticketed_entry", "CAPACITY", 0, TOP),
            "an open door for two": Request(MUSEUM, "open_door", "CAPACITY", 2, TOP),
            "a number that no literal is": Request(STOCK, "conserved", "STOCK", 0, TOP + 1),
            "a negative stock": Request(STOCK, "conserved", "STOCK", -1, TOP),
            "a can for no beans": Request(BEANS.source, "hundred_beans", "MAX_BEAN_COUNT", 0, MOST),
            "a can whose beans no Int counts": Request(BEANS.source, "hundred_beans", "MAX_BEAN_COUNT", 1, MOST + 1)}
    paths = HERE / "initial_paths.spock"
    selected = Request(paths, "selected", "SIZE", 0, TOP)
    padded = Request(paths, "padded", "SIZE", 0, 1)
    missing = Request(paths, "missing", "SIZE", 0, TOP)
    wide["a start at both ends but none at 1"] = missing
    maps = HERE / "map_values.spock"
    bounded = Request(maps, "bounded", "LIMIT", 0, 3)
    missed = Request(maps, "missed", "LIMIT", 0, 3)
    wide["the first map passes but another map fails"] = missed
    over = Request(maps, "bounded", "LIMIT", 0, TOP)
    wide["the map product exceeds the set budget"] = over
    for name, request in (("selected", selected), ("padded", padded), ("bounded", bounded)):
        result = lab.attempt(name, request)
        need(result.outcome == "safe" and result.omitted == "-", f"{request}: {result.outcome} {result.omitted}\n{result.said}")
        print(f"safe     {request}", flush=True)
    weak = {"a false invariant": ("Weak", WHOLE, "{ self.free >= 0 && self.held >= 0 }", "{ self.free >= 1 && self.held >= 0 }"),
            "an invariant that is not inductive": ("Loose", WHOLE, "inductive = [State::conservation, State::nonnegative];",
                                                   "inductive = [State::within_stock];"),
            "a removed guard on free": ("Free", WHOLE, "require self.free > 0;\n", "\n"),
            "a removed guard on held": ("Held", WHOLE, "require self.held > 0;\n", "\n"),
            "a removed capacity guard": ("Door", TICKETS, "require !CHECK_CAPACITY || self.inside.len() < CAPACITY;\n", "\n"),
            "a last bean that blocks": ("Last", BEANS, "require self.bean_count() == 1;", "require self.bean_count() == 0;"),
            "two black beans that block": ("Two", BEANS, "self.black >= 2;", "self.black >= 3;"),
            "a start with no bean": ("Empty", BEANS, "require 1 <= black + white && ", "require "),
            "a start with too many beans": ("Full", BEANS, " && black + white <= MAX_BEAN_COUNT;", ";"),
            "a start in another arm, without what the first requires": (
                "Arm", BEANS, "State { black, white }\n",
                "if black == white { State { black: MAX_BEAN_COUNT, white: MAX_BEAN_COUNT } } else { State { black, white } }\n"),
            "a step that loses what init requires": ("Gain", BEANS, "white: self.white - 2,", "white: self.white + 2,"),
            "a step that takes no bean out": ("Same", BEANS, "white: self.white - 2,", "white: self.white - 1,"),
            "a false step property": ("Parity", BEANS, "(next.white % 2 == 0)", "(next.white % 2 == 1)"),
            "a type that a state leaves": ("Type", BEANS, "    black: 0..=MAX_BEAN_COUNT,", "    black: 1..=MAX_BEAN_COUNT,")}
    # A model of an imported file with the same name also gives STOCK a value. The number in the claim could then be that one, and
    # `lost_unit` here would have its 2 for every number.
    (lab.out / "twin_ledger.spock").write_text(TWIN)
    twin = changed(lab, "Twin", LOST, "    expect = invariant(State::conservation);\n", "")
    text = (lab.out / "Twin.spock").read_text()
    (lab.out / "Twin.spock").write_text(text.replace("struct State {", "use twin_ledger { const STOCK = STOCK; }\n\nstruct State {"))
    requests = [(what, f"wide{i}", r) for i, (what, r) in enumerate(wide.items())]
    again = {name: changed(lab, name, r, old, new) for name, r, old, new in weak.values()}
    requests += [(what, name, again[name]) for what, (name, *_) in weak.items()]
    requests.append(("a name that an imported file also has", "twin", twin))
    for what, name, request in requests:
        result = lab.attempt(name, request)
        need(result.outcome == "open", f"{what}: {result.outcome}")
        if request == over:
            need("exceed the map set budget" in result.said, result.said)
        print(f"refused  {what}: {' '.join(result.said.split('init requires:')[-1].split())[:400]}", flush=True)

    half_open_controls(lab)

    # A step to an equal state owes no step property, however the source writes that state.
    idle = changed(lab, "Idle", BEANS, "== 1;\n        self\n", "== 1;\n        Self { ..self }\n")
    result = lab.attempt("idle", idle)
    need(result.outcome == "safe" and result.derived == 2, f"a copy of the last can: {result.outcome}\n{result.said}")
    print("safe     a copy of the last can", flush=True)

    # The kernel, with the certificates of requests that hold.
    good = {"safe": lab.out / "whole", "tickets": lab.out / "tickets", "loss": lab.out / "loss", "beans": lab.out / "beans"}
    for name, request in zip(good.values(), (WHOLE, TICKETS, LOST, BEANS)):
        need(lab.attempt(name.name, request).outcome != "open", f"{request}: open")
    good["selected"] = lab.out / "selected"
    good["padded"] = lab.out / "padded"
    good["bounded"] = lab.out / "bounded"
    doubled = changed(lab, "Doubled", bounded, "m[1]", "m[1] + m[1]")
    held = changed(lab, "HeldAgain", WHOLE, "require self.held > 0;\n", "\n")
    cases = [("a certificate of another source", "steps", "safe", held, "safe"),
             ("a certificate of another model", "steps", "safe", Request(STOCK, "lost_unit", "STOCK", 0, TOP), "safe"),
             ("a missing interior start", "starts", "safe", missing, "selected"),
             ("a doubled map value", "starts", "safe", doubled, "bounded"),
             ("an uncovered upper endpoint", "starts", "safe", Request(paths, "padded", "SIZE", 0, 2), "padded"),
             ("a capacity of 0 as well", "starts", "safe", Request(MUSEUM, "ticketed_entry", "CAPACITY", 0, TOP), "tickets"),
             ("a loss at 0 as well", "lost", "violation", Request(STOCK, "lost_unit", "STOCK", 0, TOP), "loss"),
             ("a loss with the credit", "lost", "violation", Request(STOCK, "conserved", "STOCK", 1, TOP), "loss"),
             ("a number that no literal is", "domain", "safe", Request(STOCK, "conserved", "STOCK", 0, TOP + 1), "safe"),
             ("a last bean that blocks", "steps", "safe", again["Last"], "beans"),
             ("a step that loses what init requires", "steps", "safe", again["Gain"], "beans"),
             ("a start with too many beans", "starts", "safe", again["Full"], "beans"),
             ("a start in another arm", "starts", "safe", again["Arm"], "beans"),
             ("a false step property", "followed", "safe", again["Parity"], "beans"),
             ("a can whose beans no Int counts", "starts", "safe",
              Request(BEANS.source, "hundred_beans", "MAX_BEAN_COUNT", 1, MOST + 1), "beans")]
    for i, (what, theorem, outcome, request, cert) in enumerate(cases):
        work = lab.out / f"kernel{i}"
        work.mkdir()
        (work / "graph.json").write_bytes(subprocess.check_output([lab.dump, request.source], cwd=ROOT, timeout=60))
        (work / "cert.json").write_bytes((good[cert] / "cert.json").read_bytes())
        text = proof_of(request, outcome, cert in ("beans", "padded"))
        run = lab.compile("Proof", text, work)
        line = next(k for k, s in enumerate(text.splitlines(), 1) if s.startswith(f"theorem {theorem} "))
        first = re.search(r"Proof\.lean:(\d+):\d+: error: (.*)", run.log)
        need(run.code == 1 and first is not None and int(first[1]) == line and "(kernel)" in first[2],
             f"{what}: expected the kernel to refuse {theorem}\n{run.log[:3000]}")
        print(f"refused  {what}: the kernel, at {theorem}", flush=True)


def recursive_starts(lab: Lab) -> None:
    """The argument can reach 2 from zero with step one, but skips it with step three."""
    old = "impl State {\n    action init() -> State { State { free: STOCK, held: 0 } }"
    for step in (1, 3):
        new = f"""fn offsets(n: Int) -> Set<Int> {{
    if n == 2 {{ {{0}} }} else {{ let rest = offsets(n + {step}); rest }}
}}
impl State {{
    action init() -> State {{
        any k in offsets(STOCK) {{ State {{ free: STOCK, held: k }} }}
    }}"""
        name = f"Recursive{step}"
        request = changed(lab, name, Request(STOCK, "conserved", "STOCK", 0, 0), old, new)
        result = lab.attempt(name, request)
        if step == 1:
            need(result.outcome == "safe", f"reachable base: {result.said[:400]}")
        else:
            need(result.outcome == "open" and "cannot reach base 2" in result.said,
                 f"skipped base: {result.said[:400]}")


def half_open_controls(lab: Lab) -> None:
    """The last member of 0..STOCK is STOCK - 1, even at the smallest positive stock."""
    source = lab.out / "HalfOpen.spock"
    source.write_text(TWIN.replace("left: Int", "left: 0..STOCK"))
    outside = Request(source, "lost_unit", "STOCK", 1, TOP)
    inside = changed(lab, "LastMember", outside, "left: STOCK", "left: STOCK - 1")
    good = lab.attempt("lastMember", inside)
    need(good.outcome == "safe", f"the last member of a half-open type: {good.said}")
    bad = lab.attempt("excludedEnd", outside)
    need(bad.outcome == "open" and "a type ends at the number" in bad.said,
         f"the excluded endpoint of a half-open type: {bad.outcome} {bad.said}")


def main() -> None:
    arguments = sys.argv[1:]
    engine = None
    if "--engine" in arguments:
        at = arguments.index("--engine")
        engine = Path(arguments[at + 1]).resolve()
        del arguments[at:at + 2]
    need(len(arguments) in (4, 6), __doc__)
    lab = Lab(*(Path(p).resolve() for p in arguments[:4]))
    lab.library()
    alone = len(arguments) == 6
    if alone:
        rows = [(Request.read(*arguments[4:]), None, None)]
    else:
        table = csv.DictReader((HERE / "targets.tsv").open(), delimiter="\t")
        rows = [(Request(Path(r["entry"]), r["model"], r["constant"], int(r["lo"]), int(r["hi"])), r["outcome"], r["omits"])
                for r in table]
    fields = "entry model constant lo hi outcome omits from_init cpu_s peak_mb cert_kb trace replayed source_sha256".split()
    with (lab.out / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for i, (request, expected, omits) in enumerate(rows):
            started = time.monotonic()
            result = lab.attempt(f"request{i}", request)
            need(expected in (None, result.outcome), f"{request}: {result.outcome} and not {expected}\n{result.said}")
            need(omits in (None, result.omitted), f"{request}: omits {result.omitted} and not {omits}\n{result.said}")
            numbers = (lab.replay(f"request{i}", request, result.cert, engine)
                       if engine and result.outcome == "violation" else [])
            cert = lab.out / f"request{i}/cert.json"
            writer.writerow(dict(entry=request.source, model=request.model, constant=request.constant, lo=request.lo, hi=request.hi,
                                 outcome=result.outcome, omits=result.omitted, from_init=result.derived or "-", cpu_s=f"{result.cpu:.1f}", peak_mb=f"{result.peak:.0f}",
                                 cert_kb=cert.stat().st_size // 1024 if cert.exists() else "-", trace=result.cert.get("length", "-"),
                                 replayed=" ".join(map(str, numbers)) or "-",
                                 source_sha256=hashlib.sha256((ROOT / request.source).read_bytes()).hexdigest()))
            f.flush()
            print(f"{result.outcome:10}{request}: {result.cpu:.1f} CPU s, {result.peak:.0f} MB, {time.monotonic() - started:.1f} s"
                  + (f", the engine agrees at {' '.join(map(str, numbers))}" if numbers else ""), flush=True)
            if result.outcome == "open":
                print(result.said)
    if alone:
        raise SystemExit(result.outcome == "open")
    recursive_starts(lab)
    controls(lab)


if __name__ == "__main__":
    main()
