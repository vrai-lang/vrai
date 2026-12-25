"""Search, prove and audit every v1.1 outcome, its claim, and its agreement with v1.0.

    python3 -B prove.py BUILD OUT LEAN DUMP SPOCK [FILE::MODEL ...]

BUILD holds a library made by build.py. OUT must not exist yet. The search proposes and the
kernel decides: a model counts only if its proof, its claim and both audits compile without an
error. Where a model has more states than LIMIT, the trace of the Rust engine (SPOCK), if it
reports one, takes the place of the search. The kernel replays it like any other trace.
Every stage of every model is one Lean process, and independent stages run side by side.
"""
import csv
import hashlib
import json
import os
import re
import runpy
import subprocess
import sys
import threading
import time
from collections import Counter
from collections.abc import Callable
from concurrent.futures import FIRST_COMPLETED, Future, ThreadPoolExecutor, wait
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
ROOT = HERE.parents[4]
JOBS = 8
LIMIT = 2000  # states a search may visit, so the most that a closure replays
SEARCH_SECONDS = 100
ENGINE_SECONDS = 40
PROOF_SECONDS = 600
# Rough kernel seconds per interpreter millisecond and per v1.0 state. They only split work.
KERNEL_RATE = 0.03
OLD_RATE = 0.8
PART_SECONDS = 20
FIELDS = ("entry model outcome scope exclusions constraints starts states source failure v10_outcome agreement "
          "parts search_ms proof_s audit_roots detail").split()
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11
"""


def coverage(text: str) -> str:
    """`canonical/jobs.py` is loaded when a lane first asks. It has a list of models by name, and the automatic
    proposer loads this module."""
    return runpy.run_path(str(FRONTEND / "canonical/jobs.py"))["coverage"](text)


def table(path: Path) -> list[dict[str, str]]:
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def export(dump: Path) -> dict[str, bytes]:
    """The corpus graphs, each checked against the pinned source and graph hashes."""
    files = table(FRONTEND.parent / "census/files.tsv")
    data = subprocess.check_output([dump, *(r["entry"] for r in files)], cwd=ROOT, timeout=90)
    graphs = {}
    for r, line in zip(files, data.splitlines(), strict=True):
        source = hashlib.sha256((ROOT / r["entry"]).read_bytes()).hexdigest()
        if (source, hashlib.sha256(line).hexdigest()) != (r["source_sha256"], r["graph_sha256"]):
            raise ValueError(f"hash drift: {r['entry']}")
        graphs[r["entry"]] = line
    return graphs


class Tasks:
    """Run named tasks once their dependencies are done. A failure cancels its dependents."""

    def __init__(self, jobs: int) -> None:
        self.jobs, self.lock = jobs, threading.Lock()
        self.todo: dict[str, tuple[list[str], Callable[[], bool], float]] = {}
        self.done: dict[str, bool] = {}

    def add(self, name: str, deps: list[str], run: Callable[[], bool], cost: float = 0) -> None:
        with self.lock:
            self.todo[name] = (deps, run, cost)

    def ready(self) -> list[str]:
        """Drop what can no longer run, then list what can, the most expensive first."""
        changed = True
        while changed:
            lost = [n for n, (deps, _, _) in self.todo.items()
                    if any(self.done.get(d) is False for d in deps)]
            for name in lost:
                del self.todo[name]
                self.done[name] = False
            changed = bool(lost)
        names = [n for n, (deps, _, _) in self.todo.items() if all(d in self.done for d in deps)]
        return sorted(names, key=lambda n: -self.todo[n][2])

    def run(self) -> None:
        active: dict[str, Future[bool]] = {}
        with ThreadPoolExecutor(self.jobs) as pool:
            while True:
                with self.lock:
                    for name in self.ready()[:self.jobs - len(active)]:
                        active[name] = pool.submit(self.todo.pop(name)[1])
                    left = len(self.todo)
                if not active:
                    if left:
                        raise RuntimeError(f"stuck: {sorted(self.todo)[:5]}")
                    return
                finished, _ = wait(active.values(), return_when=FIRST_COMPLETED)
                for name in [n for n, f in active.items() if f in finished]:
                    result = active.pop(name).result()
                    with self.lock:
                        self.done[name] = result


def settings(text: str) -> str:
    """The omitted settings in source order, as the statement's `Scope`."""
    if text == "-":
        return ".Full"
    found: list[tuple[str, int]] = []
    for item in text.split(","):
        key, at = re.match(r"(\w+)@(\d+)", item).groups()
        if key != "refines" or (key, int(at)) not in found:
            found.append((key, int(at)))
    first, *rest = (f'("{k}", {i})' for k, i in sorted(found, key=lambda x: x[1]))
    return f".Projected {first} [{', '.join(rest)}]"


def turns(depth: int) -> list[str]:
    """Every path of `depth` turns from the root of a tree."""
    return [format(i, f"0{depth}b") if depth else "" for i in range(2 ** depth)]


class Case:
    def __init__(self, index: int, row: dict[str, str], graph: bytes, build: Path, out: Path,
                 lean: Path, spock: Path, tasks: Tasks) -> None:
        if not re.fullmatch(r"\w+", row["model"]):
            raise ValueError(row["model"])
        self.row, self.lean, self.spock, self.tasks = row, lean, spock, tasks
        self.lib = build / "lib"
        self.id, self.dir = f"{index:03}", out / f"{index:03}"
        self.dir.mkdir()
        (self.dir / "graph.json").write_bytes(graph)
        self.seconds = 0.0
        self.parts = 1
        self.constrained = False
        self.reasons: set[str] = set()
        old = row["distinct_canonical_outcome"]
        self.record: dict[str, object] = dict(
            entry=row["entry"], model=row["model"], v10_outcome=old, agreement="-")
        tasks.add(f"{self.id}:search", [], self.search, 1e6)

    def compile(self, name: str, text: str) -> bool:
        """Compile one generated module. The log keeps whatever Lean said."""
        (self.dir / f"{name}.lean").write_text(text)
        start = time.monotonic()
        with (self.dir / f"{name}.log").open("wb") as log:
            try:
                code = subprocess.run(
                    [self.lean, "-j1", "-M12000", "-s262144", "-DwarningAsError=true", "-o",
                     f"{name}.olean", f"{name}.lean"], cwd=self.dir, stdout=log,
                    stderr=subprocess.STDOUT, timeout=PROOF_SECONDS,
                    env=dict(os.environ, LEAN_PATH=f"{self.dir}:{self.lib}")).returncode
            except subprocess.TimeoutExpired:
                code = None
        self.seconds += time.monotonic() - start
        if code != 0:
            said = (self.dir / f"{name}.log").read_text(errors="replace")
            why = ("timeout" if code is None else "kernel memory" if "excessive memory" in said
                   else "stack" if "deep recursion was detected" in said else "rejected")
            self.reasons.add(why)
            self.record["detail"] = f"{name}: {why}"
        return code == 0

    def add(self, name: str, deps: list[str], text: str, cost: float = 0) -> None:
        self.tasks.add(f"{self.id}:{name}", [f"{self.id}:{d}" for d in deps],
                       lambda: self.compile(name, text), cost)

    def propose(self, log: str, *witness: str) -> dict[str, list[str]]:
        """Run the untrusted search, or check the engine's trace. Returns its lines by key."""
        (self.dir / "Run.lean").write_text("import V11Search\ndef main := F0.V11.Search.main\n")
        command = [self.lean, "-j1", "--run", "Run.lean", "graph.json", self.row["model"], str(LIMIT),
                   *witness]
        log = self.dir / log
        with log.open("wb") as f:
            try:
                subprocess.run(command, cwd=self.dir, stdout=f, stderr=subprocess.STDOUT,
                               timeout=SEARCH_SECONDS, env=dict(os.environ, LEAN_PATH=str(self.lib)))
            except subprocess.TimeoutExpired:
                pass
        lines = [x.split("\t") for x in log.read_text(errors="replace").splitlines()]
        return {x[0]: x[1:] for x in lines}

    def engine(self) -> bool:
        """Ask the Rust engine for a trace. Its verdict and state counts are not used."""
        command = [self.spock, "check", self.row["entry"], "--model", self.row["model"], "--json",
                   "--no-cache", "--workers", "2"]
        try:
            r = subprocess.run(command, cwd=ROOT, capture_output=True, timeout=ENGINE_SECONDS)
            report = json.loads(r.stdout)
        except (subprocess.TimeoutExpired, json.JSONDecodeError):
            return False
        (self.dir / "engine.json").write_bytes(r.stdout)
        # A property is not part of the claim, so its trace shows nothing here.
        return bool(report["trace"]) and report["outcome"]["kind"] not in {"property", "step_property"}

    def search(self) -> bool:
        """Untrusted. Reads the model, explores it, and queues the proofs it suggests."""
        found = self.propose("search.log")
        if "scope" not in found:
            self.record.update(outcome="refused", detail=found.get("refused", ["search timeout"])[0])
            return False
        text, starts = found["scope"]
        slots = found.get("constraints", ["-"])[0]
        self.constrained = slots != "-"
        # The v1.0 census has no scope for a model it refuses. The kernel checks this one.
        if self.row["stage"] != "refused" and (self.constrained or text != self.row["exclusions"]):
            raise ValueError(("scope differs from the v1.0 census", self.row["entry"], text))
        self.record.update(exclusions=text, starts=starts, constraints=slots, source="search",
                           scope="full" if text == "-" else "projected")
        if not {"safe", "violation", "gap", "hidden"} & found.keys() and self.engine():
            told = self.propose("witness.log", "engine.json")
            if "violation" in told:
                found = told
                self.record["source"] = "engine trace"
        self.data(coverage(text))
        kind = next((k for k in ("safe", "violation") if k in found), None)
        if kind is None:
            why = next((" ".join([k, *found[k]]) for k in ("gap", "hidden", "large") if k in found),
                       "search timeout")
            self.record.update(outcome="loaded", detail=why)
            self.loads()
            return True
        count, ms = map(int, found[kind])
        failure = json.loads((self.dir / "cert.json").read_text())["failure"]
        self.record.update(outcome=kind, states=count, search_ms=ms,
                           failure=":".join(map(str, failure)) if failure else "-")
        if kind == "safe":
            self.safe(count, ms * KERNEL_RATE)
        else:
            self.violation()
        if self.record["v10_outcome"] != "-":
            self.agree()
        return True

    def data(self, scope: str) -> None:
        model = self.row["model"]
        text = f"""import V11Cert
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {scope}
def program : Program := program% "graph.json" "{model}"
"""
        if self.constrained:
            text += f"""def context : Context := ⟨program, filters% "graph.json" "{model}"⟩
theorem bound : BoundC graph model scope context := ⟨kernel_rfl%, kernel_rfl%⟩
"""
        else:
            text += "theorem bound : Bound graph model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
        self.add("Data", [], text)

    def claim(self, out: str) -> None:
        """Bind the outcome to the source: scope, constraints and open requests."""
        slots = [] if not self.constrained else str(self.record["constraints"]).split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        proof = "result" if self.constrained else {
            ".safe": "(safeC_of_safe result)"}.get(out, "(violationC_of_violation result)")
        self.add("Claim", ["Proof"], f"""import Proof
import SourceStatementV11
{HEADER}open SourceStatementV11
/-- The outcome, with everything the source sets that it does not cover. -/
theorem claimed : Claim graph model ({settings(str(self.record["exclusions"]))}) [{named}]
    (pendingOf graph model) ({out}) :=
  claim (coverage := scope) kernel_rfl% {proof}
""")
        self.audit("Claim", "claimed", ["F0.V11.readC", "F0.V11.prepare", "F0.V11.Program.look"])

    def split(self, seconds: float, count: int) -> int:
        """How many times to halve a tree so that each part takes a few seconds."""
        depth = 0
        while seconds / 2 ** depth > PART_SECONDS and count > 2 ** (depth + 2):
            depth += 1
        self.parts = max(self.parts, 2 ** depth)
        return depth

    def safe(self, count: int, seconds: float) -> None:
        """One file per subtree, then the subtrees joined at their parents."""
        depth = self.split(seconds, count)
        parts = turns(depth)
        inner = [at for d in reversed(range(depth)) for at in turns(d)]
        clean, check, good, first = (
            ("CleanC context", "Tree.every (goodC context t)", "goodC context", "startsC context t")
            if self.constrained else
            ("Clean program", "clean program t", "good program", "program.starts.all t.has"))
        text = f"import Data\n{HEADER}\n"
        for at in parts:
            text += f'def t{at} : Tree := subtree% "cert.json" "{at}"\n'
        for at in inner:
            text += (f'def v{at} : V := treeroot% "cert.json" "{at}"\n'
                     f"def t{at} : Tree := .node t{at}0 v{at} t{at}1\n")
        self.add("States", ["Data"], text +
                 f"theorem starts : {first} = true := kernel_rfl%\n")
        for at in parts:
            self.add(f"Part{at}", ["States"], f"import States\n{HEADER}\ntheorem c{at} : "
                     f"{clean} t t{at} := (kernel_rfl% : {check} t{at} = true)\n",
                     seconds / len(parts))
        text = "".join(f"import Part{at}\n" for at in parts) + HEADER + "\n"
        for at in inner:
            text += (f"theorem c{at} : {clean} t t{at} :=\n"
                     f"  {clean.split()[0]}.node c{at}0 (kernel_rfl% : {good} t v{at} = true) c{at}1\n")
        c = "C" if self.constrained else ""
        self.add("Proof", [f"Part{at}" for at in parts], text + f"""
/-- No reachable state fails, within the stated scope. -/
theorem result : Safe{c} graph model scope := safe{c} bound starts c
""")
        self.audit("Proof", "result", [f"F0.V11.read{c}", "F0.V11.Program.look",
                                       "F0.V11.closedC" if c else "F0.V11.closed_safe"])
        self.claim(".safe")

    def violation(self) -> None:
        c = "C" if self.constrained else ""
        self.add("Proof", ["Data"], f"""import Data
{HEADER}
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"

/-- The trace runs from a start, is clean until its last state, and fails there as stated. -/
theorem result : Violation{c} graph model scope trace failure := violation{c} bound kernel_rfl%
""", 10)
        self.claim(".violation trace failure")
        self.audit("Proof", "result", [f"F0.V11.read{c}", "F0.V11.Program.look", "F0.V11.broken_sound"])

    def loads(self) -> None:
        c, base, it = ("C", "p.base", "context") if self.constrained else ("", "p", "program")
        self.add("Proof", ["Data"], f"""import Data
{HEADER}
/-- The model loads and has this many initial states. Nothing is claimed about its steps. -/
theorem result : ∃ p, Bound{c} graph model scope p ∧ {base}.starts.length = {self.record["starts"]} :=
  ⟨{it}, bound, kernel_rfl%⟩
""")
        self.audit("Proof", "result", [f"F0.V11.read{c}"])

    def agree(self) -> None:
        """v1.0 and v1.1 take the same steps on everything v1.0 reaches, failures included."""
        path = self.dir / "old.json"
        if not path.exists():
            self.record["agreement"] = "no v1.0 state set"
            return
        count = len(json.loads(path.read_text()))
        depth = self.split(count * OLD_RATE, count)
        parts = turns(depth)
        inner = [at for d in reversed(range(depth)) for at in turns(d)]
        text = f"import Data\n{HEADER}\n"
        for at in parts:
            text += f'def o{at} : Old := oldsub% "old.json" "{at}"\n'
        for at in inner:
            text += (f'def w{at} : SourceSem.Val := oldroot% "old.json" "{at}"\n'
                     f'def k{at} : V := oldkey% "old.json" "{at}"\n'
                     f"def o{at} : Old := .node o{at}0 w{at} k{at} o{at}1\n")
        self.add("Olds", ["Data"], text +
                 "theorem begins : agreeStart graph model program o = true := kernel_rfl%\n")
        for at in parts:
            self.add(f"Same{at}", ["Olds"], f"import Olds\n{HEADER}\ntheorem a{at} : "
                     f"agreeOn graph model program o o{at} = true := kernel_rfl%\n", 10)
        text = "import Proof\n" + "".join(f"import Same{at}\n" for at in parts) + HEADER + "\n"
        for at in inner:
            text += (f"theorem a{at} : agreeOn graph model program o o{at} = true :=\n"
                     f"  agreeOn_node a{at}0 kernel_rfl% a{at}1\n")
        text += """
/-- The two versions agree on every state that v1.0 reaches. -/
theorem agreed : Agrees graph model program.scope := agrees bound.1 kernel_rfl% begins a

"""
        if self.record["outcome"] == "safe":
            text += """/-- So v1.0 calls this model safe as well. -/
theorem prior : F0.Canonical.Safe graph model scope := agreed.safe_iff.mpr result
"""
        else:
            text += """/-- So v1.0 cannot call this model safe either. -/
theorem prior : ¬ F0.Canonical.Safe graph model scope :=
  fun s => exclusive (agreed.safe_iff.mp s) result
"""
        self.add("Agree", ["Proof", *(f"Same{at}" for at in parts)], text)
        self.audit("Agree", "prior", ["F0.V11.read", "F0.Canonical.read", "F0.V11.agrees"])

    def audit(self, module: str, root: str, needs: list[str]) -> None:
        names = ", ".join(f"``{n}" for n in needs)
        self.add(f"{module}Audit", [module], f"import {module}\nimport V11Audit\n"
                 f'#eval auditRoot ``{root} [{names}] "{root}"\n')

    def finish(self) -> dict[str, str]:
        def ok(name: str) -> bool:
            return self.tasks.done.get(f"{self.id}:{name}") is True

        record = self.record
        record.update(audit_roots=ok("ProofAudit") + ok("ClaimAudit") + ok("AgreeAudit"), parts=self.parts,
                      proof_s=f"{self.seconds:.1f}")
        needed = {"refused": [], "loaded": ["ProofAudit"]}.get(
            str(record["outcome"]), ["ProofAudit", "ClaimAudit"])
        if not all(map(ok, needed)):
            # Out of time, memory or stack is no verdict. Any other rejection is a bug.
            record["outcome"] = "failed" if "rejected" in self.reasons else "resource"
        if record["v10_outcome"] != "-" and record["agreement"] == "-":
            record["agreement"] = "proved" if ok("AgreeAudit") else "failed"
        return {k: str(record.get(k, "-")) for k in FIELDS}


def main() -> None:
    build, out, lean, dump, spock = (Path(x).resolve() for x in sys.argv[1:6])
    wanted = set(sys.argv[6:])
    rows = table(FRONTEND / "census/unified/coverage.tsv")
    if len(rows) != 294 or sum(r["distinct_canonical_outcome"] != "-" for r in rows) != 52:
        raise ValueError("census drift")
    out.mkdir()
    graphs = export(dump)
    tasks = Tasks(JOBS)
    cases = [Case(i, r, graphs[r["entry"]], build, out, lean, spock, tasks) for i, r in enumerate(rows)
             if not wanted or f"{Path(r['entry']).stem}::{r['model']}" in wanted]
    start = time.monotonic()
    tasks.run()
    results = [c.finish() for c in cases]
    with (out / "v11_coverage.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    for key, n in sorted(Counter((r["outcome"], r["scope"]) for r in results).items()):
        print(*key, n)
    print("agreement", dict(Counter(r["agreement"] for r in results if r["v10_outcome"] != "-")))
    print("audited roots", sum(int(r["audit_roots"]) for r in results))
    print(f"wall {time.monotonic() - start:.0f}s, Lean {sum(c.seconds for c in cases):.0f}s")
    bad = [r for r in results if r["outcome"] == "failed" or r["agreement"] not in {"-", "proved"}
           or r["v10_outcome"] not in {"-", r["outcome"]}]
    for r in bad:
        print("BAD", r["entry"], r["model"], r["outcome"], r["agreement"], r["detail"])
    raise SystemExit(bool(bad))


if __name__ == "__main__":
    main()
