"""Prove v1.1 models safe by symbolic induction, without listing a state.

    python3 -B prove.py BUILD OUT LEAN DUMP WRITER [FILE::MODEL ...]

BUILD holds a library made by build.py, and WRITER is the program made by native.py. OUT must not exist
yet. `SymHint` proposes the skeleton, the predicates and the case analysis, and the kernel decides. Every
result is a `SourceStatementV11.Claim`, a `StepStatementV11.Claim` for a row with `edges=N`, or a
`RefineStatementV11.Claim` for a row with `maps=N`. A model counts only if its proof and its audit both compile.
Without names, every model of targets.tsv runs, one after the other. A name may also be in open.tsv, which
lists the models that are not proved.

Four pieces of one model are checked at once, or JOBS if that is lower (../worker_limit.py). Only as many run Lean at once as
fit in the memory of the machine at the cap (slots.py). With SAMPLE=n only n pieces of each run are
checked, the time of the rest is projected, and nothing is proved.

A piece with a receipt is not proved again (`receipts.py`, which also says what RECEIPTS=lane and off mean). The audit always runs. `cpu_s` and `peak_mb` are what the proof cost when each piece was checked, by this run
or an earlier one. `receipts.tsv` beside the proof says which, and the last line how much this run spent.
"""
import contextlib
import csv
import hashlib
import json
import os
import re
import runpy
import shutil
import subprocess
import sys
import threading
import time
from collections.abc import Mapping
from concurrent.futures import ThreadPoolExecutor
from functools import cached_property
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
sys.path.append(str(HERE))
import slots  # noqa: E402
from receipts import CacheError, Plan, Receipts, asked_trust, cache_build, take  # noqa: E402
sys.path.append(str(HERE.parent))
from worker_limit import limited  # noqa: E402

FRONTEND = HERE.parent
ROOT = HERE.parents[4]
v11 = runpy.run_path(str(FRONTEND / "v11/prove.py"))


class Pins(Mapping):
    """The corpus sources and graphs, as every lane pins them. The table is read when a lane first asks for a pin: the
    automatic proposer loads this module and must read no table of models."""

    @cached_property
    def rows(self) -> dict[str, dict[str, str]]:
        return {r["entry"]: r for r in v11["table"](FRONTEND.parent / "census/files.tsv")}

    def __getitem__(self, entry: str) -> dict[str, str]:
        return self.rows[entry]

    def __iter__(self):
        return iter(self.rows)

    def __len__(self) -> int:
        return len(self.rows)


PINS = Pins()
MEMORY = slots.MEMORY  # MB for each process that checks a proof
SECONDS = 1800  # wall time for one process
SAMPLE = int(os.environ.get("SAMPLE", "0"))  # check only this many pieces of each run, and project the time
JOBS = 4  # processes for the pieces of one model, or fewer if the environment has a lower JOBS
# Neighbours share a process up to this weight, in nodes of the certificate. 1,000 nodes cost at most about 2.6 CPU s
# on the targets and a process 0.6. It is a constant, because another cut makes other modules and so other receipts.
GROUP = 9000
# What a theorem weighs when shares are dealt, if nobody weighed it: a piece of the refinement of barriers::six takes
# 1.8 CPU s on average, the time of about this many nodes there.
UNWEIGHED = 1200
AUDITS = ("ProofAudit", "SettledAudit")  # they run every time. The second is that of ../v11_progress/check.py
UNSAVED = ("Data", *AUDITS)  # Data proves nothing and is large
FLAGS = ["-DwarningAsError=true"]
FIELDS = ("entry model outcome scope exclusions constraints states cells facts predicates parts hint_s kernel_s cpu_s "
          "peak_mb cert_kb audit_roots detail").split()
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11 F0.V11.Sym F0.V11.Loads SourceStatementV11
"""


MAPS = ("image", "seen", "opened", "moved")  # the phases of the writer that are about a refinement
TEMPLATE = "template"  # the hint model of a file in templates/, which is made for each target


def supplied(path: str) -> list[str]:
    """The predicates that a template names in its first line."""
    first = (HERE / path).read_text().splitlines()[0]
    if not re.fullmatch(r"// invariants: \w+::\w+(, \w+::\w+)*", first):
        raise ValueError(f"{path}: the first line does not name the invariants")
    return first.removeprefix("// invariants: ").split(", ")


def instance(path: str, model: str) -> str:
    """A template has predicates and no model. This is the model that asks them of a target."""
    return f"\nmodel {TEMPLATE} {{\n    ..{model};\n    invariants = [{', '.join(supplied(path))}];\n}}\n"


def said(found: dict[str, Any]) -> str:
    """A diagnosis in one line. The file beside the certificate has all of it."""
    lost, cti = found["lost"], found["cti"]
    what = (f"clause {lost['clause']} of {lost.get('name', 'invariant ' + str(lost['invariant']))} is lost" if lost
            else found["obligation"])
    where = " / ".join(found["branch"]) or "the source state"
    weak = {"edges": "a property fails or the hint is too weak"}.get(
        found["phase"], "the map fails or the hint is too weak" if found["phase"] in MAPS else "the hint is not inductive")
    says = (f"counterexample to induction: {cti['why']}, so {weak}, which refutes no model" if cti
            else "no counterexample to induction found")
    return " ".join(f"{found['phase']}: {what} at {where}; {says}".split())


class OverMemory(RuntimeError):
    """The kernel stopped at the memory limit of its process."""


def lean_flags(memory: int) -> list[str]:
    return ["-j1", f"-M{memory}", "-s262144"]


def nodes(term: Any) -> int:
    """The size of a part of a certificate, which goes with the time that the kernel takes for it."""
    count, todo = 0, [term]
    while todo:
        x = todo.pop()
        count += 1
        if isinstance(x, list):
            todo += x
    return count


def piece_weights(top: Any, groups: list[Any], ranges: list[Any]) -> list[int]:
    """The weight of each piece of a run, in the order of its theorems. Without groups the top is all there is."""
    return [sum(nodes(groups[g][0]) + nodes(groups[g][1][p:q]) for g in range(a, min(b, len(groups)))) or nodes(top)
            for a, (b, parts) in ranges for p, q in parts]


def grouped(weights: list[int], each: int) -> list[range]:
    """Neighbours that share a process: EACH of them, and more while they stay under GROUP together."""
    groups: list[range] = []
    total = 0
    for i, weight in enumerate(weights):
        if groups and (len(groups[-1]) < each or total + weight <= GROUP):
            groups[-1], total = range(groups[-1].start, i + 1), total + weight
        else:
            groups.append(range(i, i + 1))
            total = weight
    return groups


def joined(lemma: str, names: list[str]) -> str:
    """One proof from neighbours, joined from the left."""
    whole = names[0]
    for name in names[1:]:
        whole = f"({lemma} {whole} {name})"
    return whole


class Model:
    """One row of targets.tsv in a directory of its own."""

    # Some controls run the step certificate with #eval to build a second, altered certificate.
    step_decl = 'def step : StepCert := sym% "cert.json" "step"'

    def __init__(self, row: dict[str, str], paths: dict[str, Path]) -> None:
        if not re.fullmatch(r"\w+", row["model"]):
            raise ValueError(row["model"])
        self.row, self.paths = row, paths
        self.dir = paths["out"] / f"{Path(row['entry']).stem}_{row['model']}"
        self.dir.mkdir()
        self.cpu, self.peak = 0.0, 0.0
        self.modules: list[str] = []
        self.receipts: Receipts | None = paths.get("receipts")
        self.made: dict[str, Plan] = {}
        self.costs: dict[str, tuple[float, float]] = {}  # CPU seconds and peak MB of each module
        self.spared, self.reused = 0.0, 0  # CPU seconds and modules that receipts spared this run
        self.projected = 0.0
        self.setting: dict[str, Any] | None = None
        self.requests: list[tuple[int, int]] = []
        self.lock = threading.Lock()
        self.record: dict[str, object] = dict(
            entry=row["entry"], model=row["model"], exclusions=row["exclusions"], constraints=row["constraints"],
            states=row["states"], scope="full" if row["exclusions"] == "-" else "projected", outcome="-",
            audit_roots=0, detail="-")

    def graph(self, name: str, *adds: str, more: str = "") -> None:
        """The graph of the entry, with the text of these files of this lane after it, and then `more`."""
        entry = self.row["entry"]
        if adds or more:
            self.source(name, "\n".join([(ROOT / entry).read_text(), *((HERE / x).read_text() for x in adds), more]))
            return
        graph = self.dump(ROOT)
        pin = PINS.get(entry)
        found = (hashlib.sha256((ROOT / entry).read_bytes()).hexdigest(),
                 hashlib.sha256(graph.splitlines()[0]).hexdigest())
        if pin and found != (pin["source_sha256"], pin["graph_sha256"]):
            raise ValueError(f"hash drift: {entry}")
        (self.dir / name).write_bytes(graph)

    def source(self, name: str, text: str) -> None:
        """The graph of this text in the place of the entry, as NAME.json. The sources stay in NAME."""
        place = self.dir / name / self.row["entry"]
        place.parent.mkdir(parents=True)
        for other in (ROOT / self.row["entry"]).parent.glob("*.spock"):  # it may use another module
            shutil.copy(other, place.parent)
        place.write_text(text)
        (self.dir / f"{name}.json").write_bytes(self.dump(self.dir / name))

    def dump(self, cwd: Path) -> bytes:
        done = subprocess.run([self.paths["dump"], self.row["entry"]], cwd=cwd, capture_output=True, timeout=90)
        if done.returncode:
            raise RuntimeError(f"{self.row['entry']}: {done.stderr.decode()[:300]}")
        return done.stdout

    def run(self, name: str, command: list[object], memory: int | None, cwd: Path | None = None) -> str:
        """Run Lean, or without a memory limit the certificate writer, and record CPU time and peak memory."""
        program = [self.paths["writer"]] if memory is None else [self.paths["lean"], *lean_flags(memory)]
        cwd = cwd or self.dir
        slot = contextlib.nullcontext() if memory is None else slots.LEAN
        with slot, (self.dir / f"{name}.log").open("wb") as log:
            lean = subprocess.Popen([*program, *command], cwd=cwd, stdout=log, stderr=subprocess.STDOUT,
                                    env=cache_build.lean_environment(f"{cwd}:{self.paths['build'] / 'lib'}"))
            limit = threading.Timer(SECONDS, lean.kill)
            limit.start()
            _, status, usage = os.wait4(lean.pid, 0)
            limit.cancel()
            lean.returncode = os.waitstatus_to_exitcode(status)
        seconds = usage.ru_utime + usage.ru_stime
        peak = usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
        said = (self.dir / f"{name}.log").read_text(errors="replace")
        over = bool(lean.returncode) and memory is not None and "excessive memory consumption" in said
        self.tally(name, seconds, peak, kept=not over)
        if lean.returncode:
            # A writer names the failed obligation before the (possibly large) state.
            detail = said.strip() if memory is None else said.strip()[-600:]
            raise (OverMemory if over else RuntimeError)(f"{name}: {lean.returncode} {detail}")
        return said

    def tally(self, name: str, seconds: float, peak: float, kept: bool = True) -> None:
        """Count a process. One that reached the memory limit made no part of the proof, so only its time counts."""
        with self.lock:
            self.cpu, self.peak = self.cpu + seconds, max(self.peak, peak) if kept else self.peak
            self.costs[name] = seconds, peak
            with (self.dir / "stages.tsv").open("a") as f:
                f.write(f"{name}\t{seconds:.2f}\t{peak:.0f}\n")

    def module(self, name: str, text: str) -> str:
        """Check a module, or take its receipt."""
        (self.dir / f"{name}.lean").write_text(text)
        command = [*FLAGS, "-o", f"{name}.olean", f"{name}.lean"]
        if self.receipts is None or name in AUDITS:
            return self.run(name, command, MEMORY)
        plan = self.made[name] = self.receipts.plan(self.dir, name, self.key_flags(), self.made)
        found = None if name in UNSAVED else self.receipts.find(plan)
        if found:
            take(found, self.dir / f"{name}.olean")
            (self.dir / f"{name}.log").write_text("")
            self.tally(name, found.cpu_s, found.peak_mb)
            self.note(plan, "reused", found.cpu_s)
            return ""
        stage = self.receipts.stage(plan, self.dir)
        said = self.run(name, command, MEMORY, stage)
        olean = self.dir / f"{name}.olean"
        os.replace(stage / olean.name, olean)
        shutil.rmtree(stage)
        seconds, peak = self.costs[name]
        if name not in UNSAVED:
            self.receipts.save(plan, olean, seconds, peak)
        self.note(plan, "proved", seconds)
        return said

    @staticmethod
    def key_flags() -> list[str]:
        return [*lean_flags(MEMORY), *FLAGS]

    def note(self, plan: Plan, how: str, seconds: float) -> None:
        """Say in receipts.tsv whether this run checked a module."""
        with self.lock:
            if how == "reused":
                self.spared, self.reused = self.spared + seconds, self.reused + 1
            with (self.dir / "receipts.tsv").open("a") as f:
                f.write(f"{plan.name}\t{how}\t{seconds:.2f}\t{plan.key}\n")

    def known(self, texts: dict[str, str]) -> bool:
        """Whether each of these modules has a receipt. Then their group reached the limit before."""
        if self.receipts is None:
            return False
        for name, text in texts.items():
            (self.dir / f"{name}.lean").write_text(text)
            plan = self.receipts.plan(self.dir, name, self.key_flags(), self.made)
            (self.dir / f"{name}.lean").unlink()
            if self.receipts.find(plan) is None:
                return False
        return True

    def theorems(self, name: str, claims: list[str], weights: list[int] | None = None) -> list[str]:
        """Prove that each of these is true, a few in each module. Returns the names."""
        texts = [f"theorem {name}{i} : {claim} = true := kernel_rfl%\n" for i, claim in enumerate(claims)]
        groups = grouped(weights or [GROUP] * len(texts), int(self.row["each"]))
        modules = [(f"{name.capitalize()}{i}", [texts[t] for t in group]) for i, group in enumerate(groups)]
        costs = weights or [UNWEIGHED] * len(texts)
        self.planned({module: sum(costs[t] for t in group) for (module, _), group in zip(modules, groups)})
        chosen, before = modules, self.cpu
        if SAMPLE and len(modules) > SAMPLE:
            chosen = [modules[(2 * i + 1) * len(modules) // (2 * SAMPLE)] for i in range(SAMPLE)]
        with ThreadPoolExecutor(limited(JOBS)) as pool:
            for made in pool.map(lambda x: self.group(*x), chosen):
                self.modules += made
        if chosen:
            self.projected += (self.cpu - before) * (len(modules) / len(chosen) - 1)
        self.record["parts"] = int(self.record.get("parts", 0)) + len(claims)
        return [f"{name}{i}" for i in range(len(claims))]

    def planned(self, weights: dict[str, int]) -> None:
        """Called with the groups of a run before any is checked. A job that has a share of them chooses here."""

    def group(self, name: str, texts: list[str]) -> list[str]:
        """Check pieces in one process, and each alone if together they reach the memory limit. Returns the modules."""
        whole = f"import Data\n{HEADER}\n"
        alone = {f"{name}Alone{i}": whole + text for i, text in enumerate(texts)}
        if len(texts) == 1 or not self.known(alone):
            try:
                self.module(name, whole + "".join(texts))
                return [name]
            except OverMemory:
                if len(texts) == 1:
                    raise
                print(f"{self.row['model']}: {name} reached {MEMORY} MB, so its {len(texts)} pieces go alone", flush=True)
        for module, text in alone.items():
            self.module(module, text)
        return list(alone)

    def pieces(self, name: str, run: str, args: str, ranges: list[Any], weights: list[int] | None = None) -> str:
        """Prove a run piece by piece: ranges of groups, each with ranges of parts. Returns the term for all."""
        names = iter(self.theorems(name, [f"{run} {args} {a} {b} {p} {q}" for a, (b, parts) in ranges for p, q in parts],
                                   weights))
        return joined(f"{run}_groups", [joined(f"{run}_parts", [next(names) for _ in parts]) for _, (_, parts) in ranges])

    def frames(self, name: str, frames: str, ranges: list[Any], terms: list[Any] | None = None) -> str:
        """Prove that frames are what they say."""
        names = self.theorems(name, [f"decided (tables context.base.prog hint) {frames} {a} {b}" for a, b in ranges],
                              None if terms is None else [nodes(terms[a:b]) for a, b in ranges])
        return joined("decided_join", names) if names else "kernel_rfl%"

    def imports(self) -> str:
        return "".join(f"import {m}\n" for m in self.modules)

    def option(self, name: str) -> str | None:
        """The value of an option of the writer, if the row has it."""
        return next((x.removeprefix(f"{name}=") for x in self.row["options"].split() if x.startswith(f"{name}=")), None)

    @property
    def edges(self) -> str | None:
        """The place of `step_properties` in the model, if this row claims them. Then the claim is that of
        `StepStatementV11`, and `exclusions` does not list the setting."""
        return self.option("edges")

    @property
    def maps(self) -> str | None:
        """The place of `refines` in the model, if this row claims every request of it. Then the claim is that of
        `RefineStatementV11`, and `exclusions` does not list the setting."""
        return self.option("maps")

    def scope(self) -> str:
        """What the semantics of the states leaves out: the exclusions, and the step properties if there are any."""
        left = [] if self.row["exclusions"] == "-" else self.row["exclusions"].split(",")
        if self.edges:
            left.append(f"step_properties@{self.edges}")
        return ",".join(sorted(left, key=lambda x: int(x.split("@")[1].split(":")[0]))) or "-"

    def statement(self, left: str = "[]") -> str:
        """The claim of this row. With `maps`, `left` says which requests are open."""
        slots = [] if self.row["constraints"] == "-" else self.row["constraints"].split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        claim, properties, pending = "Claim", "", "(pendingOf graph model)"
        if self.edges:
            names = ", ".join(json.dumps(x) for x in self.setting["names"])
            claim, properties = "StepStatementV11.Claim", f" (some ⟨{self.setting['position']}, [{names}]⟩)"
        if self.maps:
            # Every request is listed as selected, and none is left open.
            requests = ", ".join(f"(⟨{p}, {i}⟩, .selected)" for p, i in self.requests)
            claim = "RefineStatementV11.Claim"
            properties = f"{properties or ' none'} [{requests}]"
            pending = left
        route = " .finite" if self.maps else ""
        return (f"{claim} graph model{route} ({v11['settings'](self.row['exclusions'])}) [{named}]{properties} "
                f"{pending} (.safe)")

    def hint(self) -> None:
        """Write the certificate. This process is untrusted, and no proof depends on how it ran."""
        adds = [] if self.row["adds"] == "-" else [self.row["adds"]]
        self.graph("graph" if adds else "graph.json", *adds)
        source, model = "graph.json", self.row["model"]
        if self.row["hint"] != "-":
            path, model = self.row["hint"].split("::")
            source = "hint.json"
            self.graph("hint", *adds, path, more=instance(path, self.row["model"]) if model == TEMPLATE else "")
        options = [] if self.row["options"] == "-" else self.row["options"].split()
        before = self.cpu
        said = self.run("hint", ["graph.json", self.row["model"], source, model, "cert.json", *options], None)
        sizes = next(x.split("\t") for x in said.splitlines() if x.startswith("cells\t"))
        self.record.update(zip(sizes[::2], sizes[1::2]), hint_s=f"{self.cpu - before:.1f}",
                           cert_kb=(self.dir / "cert.json").stat().st_size // 1000)

    def data(self) -> None:
        """The source and the certificate, as terms."""
        model = self.row["model"]
        at = f'"graph.json" "{model}"'
        hint, more = 'sym% "cert.json" "hint"', ""
        if self.edges:
            # The writer's hint has no table for the step properties. It is that of the source.
            hint = f'{{ ({hint} : Hint) with steps := judged.table.prog }}'
            more = f"""
/-- The step properties, and the table that they run on. No start of it is listed. -/
def judged : Judged := judged% {at}
"""
        scope = v11["coverage"](self.scope())
        if self.maps:
            # The semantics of the states leaves the requests out, whatever they name. `describes` checks this.
            scope = "context.base.scope"
            more += f"""
/-- What the source says of its requests, and each with the table that the loader links for it. -/
def standings : List (Occurrence × Standing) := standings% {at}
""" + "".join(f"""def refined{i} : Refined := refined% {at} {i}
def map{i} : MapCert := sym% "cert.json" "map{i}"
""" for i in range(len(self.requests)))
        self.module("Data", f"""import SymRead
import SymRefine
import SourceStatementV11
import StepStatementV11
import RefineStatementV11
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"

/-- No start is listed here, and no state is anywhere else. -/
def context : Context := contextStub% {at}
def scope : F0.Canonical.Coverage := {scope}
def place : Nat := initPlace% {at}
def asked : List Filter := asked% {at}
{more}
/-- The skeleton of the states and the predicates that they satisfy. -/
def hint : Hint := {hint}
def startFrames : List Frame := sym% "cert.json" "startFrames"
def start : Cert Landing := sym% "cert.json" "start"
def startSubs : Subs Landing := sym% "cert.json" "startSubs"
def pick : List Pick := sym% "cert.json" "pick"
{self.step_decl}
""" + ("""
def edges : EdgeCert := sym% "cert.json" "edges"
def table : Cert Landing := sym% "cert.json" "table"
def tableSubs : Subs Landing := sym% "cert.json" "tableSubs"
def tablePick : List Pick := sym% "cert.json" "tablePick"
""" if self.edges else ""))

    def prove(self) -> None:
        self.hint()
        cert = json.loads((self.dir / "cert.json").read_text())
        self.setting = cert.get("setting")
        self.requests = [(p, i) for p, i in cert["requests"]]
        before = self.cpu
        self.data()
        self.module("Loaded", f"""import Data
{HEADER}
theorem around : AroundC graph model context place := aroundC asked kernel_rfl% fun _ => kernel_rfl%
theorem same_scope : context.base.scope = scope := kernel_rfl%
""")
        frames = self.frames("startframe", "startFrames", cert["startFrameParts"], cert["startFrames"])
        run = self.pieces("start", "startRun", "context hint place startFrames start startSubs", cert["startParts"],
                          piece_weights(cert["start"], cert["startSubs"], cert["startParts"]))
        self.module("Begun", f"""import Loaded
{self.imports()}{HEADER}
theorem first_start : startRest context place pick = true := kernel_rfl%
theorem starts : startCheck context hint place startFrames start pick startSubs = true :=
  startCheck_of first_start (k := {len(cert["startFrames"])}) {frames} {run} kernel_rfl%

/-- The starts, bound to the source and not listed. -/
theorem begun : ∃ raw, BoundC graph model scope (startAt context raw) ∧ raw ≠ [] ∧
    ∀ v ∈ raw, Enters context (hint.Inv (tables context.base.prog hint)) none v :=
  Sym.begun hint around same_scope starts
""" if not SAMPLE else "")
        self.modules = ["Begun"]
        _, terms, top, subs, own_top, own_subs = cert["step"]  # the fields of `StepCert`
        frames = self.frames("frame", "step.frames", cert["frameParts"], terms)
        own = self.pieces("own", "stepOwn", "context hint step", cert["ownParts"],
                          piece_weights(own_top, own_subs, cert["ownParts"]))
        run = self.pieces("step", "stepRun", "context hint step", cert["stepParts"],
                          piece_weights(top, subs, cert["stepParts"]))
        judged = self.judged(cert) if self.edges else ""
        mapped = self.mapped(cert) if self.maps else ""
        if SAMPLE:
            self.record.update(outcome="sampled", detail=f"projected {self.cpu + self.projected:.0f} CPU s")
            return
        self.module("Proof", f"""{self.imports()}{HEADER}
theorem steps : stepCheck context hint step = true :=
  stepCheck_of (k := {len(cert["step"][1])}) {frames} {own} {run} kernel_rfl%
{judged}{mapped}{"" if judged or mapped else f'''
/-- No reachable state fails, within the stated scope and constraints. -/
theorem result : {self.statement()} :=
  claim (coverage := scope) kernel_rfl% (Sym.safe hint around same_scope starts steps)
'''}""")
        self.record["kernel_s"] = f"{self.cpu - before:.1f}"
        names = ", ".join(f"``{n}" for n in ("F0.V11.prepare", "F0.V11.readC", "F0.V11.Program.look"))
        needs = f"([{names}] ++ {self.needs()})"
        self.module("ProofAudit", f"""import Proof
import SymAudit
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : {self.statement()} := _root_.result
#eval auditSym `result {needs} "result"
""")
        self.record.update(outcome="safe", audit_roots=1)
        covered = []
        if self.edges:
            covered.append(f"step_properties@{self.edges}: {' '.join(self.setting['names'])}")
        if self.maps:
            covered.append(f"refines@{self.maps}: {len(self.requests)} of {len(self.requests)} requests")
        if covered:
            self.record["detail"] = f"covers {', '.join(covered)}"

    def needs(self) -> str:
        """What the audit asks for beyond every symbolic root."""
        if self.maps:
            return "refineNeeds ++ edgeTable" if self.edges else "refineNeeds"
        return "edgeNeeds" if self.edges else "[``SourceStatementV11.claim]"

    def judged(self, cert: dict[str, Any]) -> str:
        """Prove what the step properties add. Returns the rest of the module with the result."""
        table = self.pieces("table", "startRun", "judged.states anything judged.place [] table tableSubs", cert["tableParts"])
        run = self.pieces("edge", "edgeRun", "context hint judged.properties edges", cert["edgeParts"])
        return f"""
/-- The properties of the source, on the table that the loader links for them. -/
theorem properties : AroundS graph model judged := fun _ => kernel_rfl%
theorem numbers : numbered 0 judged.setting.names judged.preds = some judged.properties := kernel_rfl%

/-- `init` runs through on that table too. -/
theorem first_table : startRest judged.states judged.place tablePick = true := kernel_rfl%
theorem table_starts : startCheck judged.states anything judged.place [] table tablePick tableSubs = true :=
  startCheck_of first_table (k := 0) kernel_rfl% {table} kernel_rfl%

/-- Every raw step from a state of the invariant satisfies the properties. -/
theorem kept : edgeCheck context hint judged.properties edges = true := edgeCheck_of {run} kernel_rfl%
""" + ("" if self.maps else f"""
/-- No reachable state fails and every step satisfies the step properties, within the stated scope and
constraints. -/
theorem result : {self.statement()} :=
  StepStatementV11.claim (coverage := scope) kernel_rfl%
    (Sym.safeS hint around same_scope starts steps anything properties numbers table_starts rfl kept)
""")

    def mapped(self, cert: dict[str, Any]) -> str:
        """Prove that every request holds. Returns the rest of the module with the result."""
        text, maps = "", ".nil"
        for i, parts in enumerate(cert["mapParts"]):
            r, t, c = f"refined{i}", f"map{i}", "context hint"
            runs = zip(("next", "init", "seen", "opened", "moved"),
                       (f"{r} {t}.image", f"{r} {t}.image", f"{c} {r} {t}", f"{c} place {r} {t}", f"{c} {r} {t}"),
                       parts, strict=True)
            fields = "\n".join(f"  {n} := whole_of {self.pieces(f'{n}{i}x', f'{n}Run', args, ranges)} kernel_rfl%"
                               for n, args, ranges in runs)
            text += f"""
/-- The images of the states, starts and steps of the invariant are those of the spec that request {i} names. -/
theorem mapped{i} : MapCheck context hint place {r} {t} where
{fields}
"""
        for i in reversed(range(len(self.requests))):
            maps = f"(.cons map{i} mapped{i} {maps})"
        refined = ", ".join(f"refined{i}" for i in range(len(self.requests)))
        if self.edges:
            proof = ("Sym.safeSR hint around same_scope starts steps anything properties numbers table_starts rfl kept "
                     f"requests {maps}")
        else:
            proof = f"Sym.safeR hint (stepFree_sound (g := graph) (m := model) kernel_rfl%) around same_scope starts steps requests {maps}"
        return f"""{text}
/-- The source asks for these requests and no others. No start was listed to find them. -/
theorem requests : AroundR graph model .finite standings [{refined}] := aroundR kernel_rfl%
theorem none_open : RefineStatementV11.pendingOf graph model .finite .safe = [] := kernel_rfl%

theorem claimed : {self.statement("(RefineStatementV11.pendingOf graph model .finite .safe)")} :=
  RefineStatementV11.claim (coverage := scope) kernel_rfl%
    ({proof})

/-- No reachable state fails and every request holds, within the stated scope and constraints. -/
theorem result : {self.statement()} := none_open ▸ claimed
"""

    def diagnosis(self, cert: str = "cert.json", names: list[str] | None = None) -> dict[str, Any] | None:
        """What the writer says of the first branch that it could not close, if it got that far. The names are
        those of the predicates of the hint, by default the ones that its template supplies."""
        path = self.dir / f"{cert}.failure"
        if not path.exists():
            return None
        found = json.loads(path.read_text())
        if found["refutes_model"] is not False:
            raise ValueError("the writer refutes no model")
        if names is None:
            path, _, model = self.row["hint"].partition("::")
            names = supplied(path) if model == TEMPLATE else []
        for place in (found["lost"], (found["cti"] or {}).get("breaks")):
            if place and names:
                place["name"] = names[place["invariant"]]
        return found

    def attempt(self) -> dict[str, object]:
        """A model is `safe` with a proof and `open` without one. There is no third outcome: a counterexample
        to induction says that the hint is not inductive, and nothing here looks for a reachable violation."""
        try:
            self.prove()
        except CacheError:
            raise  # a broken receipt or key says nothing about the model
        except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
            found = self.diagnosis()
            self.record.update(outcome="open", detail=said(found) if found else " ".join(str(e).split())[-400:])
        self.record.update(cpu_s=f"{self.cpu:.1f}", peak_mb=f"{self.peak:.0f}")
        return {k: self.record.get(k, "-") for k in FIELDS}


def named(row: dict[str, str]) -> str:
    return f"{Path(row['entry']).stem}::{row['model']}"


def main() -> None:
    names = ("build", "out", "lean", "dump", "writer")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:6], strict=True)}
    wanted = set(sys.argv[6:])
    rows = v11["table"](HERE / "targets.tsv")
    if wanted:
        rows = [r for r in rows + v11["table"](HERE / "open.tsv") if named(r) in wanted]
        if len(rows) != len(wanted):
            raise SystemExit("not in targets.tsv or open.tsv")
    try:
        trust = asked_trust()
        # A sample measures what a proof costs, so it takes no receipts.
        paths["receipts"] = None if SAMPLE or trust.mode == "off" else Receipts(paths["build"], paths["lean"], trust)
    except CacheError as e:
        raise SystemExit(f"error: {e}")
    paths["out"].mkdir(parents=True)
    start, failed, spent, spared, reused = time.monotonic(), False, 0.0, 0.0, 0
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in rows:
            model = Model(row, paths)
            record = model.attempt()
            spent, spared, reused = spent + model.cpu - model.spared, spared + model.spared, reused + model.reused
            writer.writerow(record)
            f.flush()
            failed |= record["outcome"] != "safe"
            print(*(f"{k}={record[k]}" for k in FIELDS[2:]), named(row), flush=True)
    print(f"wall {time.monotonic() - start:.0f}s")
    print(f"receipts {trust.mode}: this run spent {spent:.1f} CPU s, and {reused} modules with a receipt spared {spared:.1f}")
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
