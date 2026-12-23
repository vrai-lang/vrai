"""Prove v1.1 outcomes from the Rust engine's states and traces.

    python3 -B prove.py BUILD OUT LEAN DUMP SPOCK [FILE::MODEL ...]

BUILD holds a library made by build.py. OUT must not exist yet. The engine proposes states or a
trace, `V11Hint` says where each successor sits, and the kernel decides. Every result is a
`SourceStatementV11.Claim`. A model counts only if its proof and its audit both compile. Without names, every model of models.tsv runs.
"""
import csv
import json
import os
import re
import runpy
import subprocess
import sys
import threading
import time
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
ROOT = HERE.parents[4]
v11 = runpy.run_path(str(FRONTEND / "v11/prove.py"))
engine = runpy.run_path(str(HERE / "engine.py"))
JOBS = int(os.environ.get("JOBS", "10"))
PROOF_SECONDS = 3600  # wall time, and the machine may be shared
KERNEL_RATE = 0.03  # kernel seconds per interpreter millisecond, only used to split work
PART_SECONDS = 25
LOAD_PIECES = int(os.environ.get("LOAD_PIECES", "96"))
SPAN = 12  # trace steps in one file
FIELDS = ("entry model method outcome scope exclusions constraints starts states failure parts proved_s wall_s cpu_s "
          "audit_roots detail").split()
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11 SourceStatementV11
"""
FAST = HEADER + "open F0.V11.Fast\n"
BASE = "import SourceStatementV11\nimport CanonicalQuote\n"
CAP = engine["LIMIT"]


def capped(states: Path) -> int:
    """The number of states in the engine's answer. More than CAP are never replayed."""
    count = len(json.loads(states.read_text())["certificate"]["nodes"])
    if count > CAP:
        raise ValueError(f"{count} states, over the cap of {CAP}")
    return count


class Case:
    def __init__(self, index: int, row: dict[str, str], graph: bytes, scope: str, constraints: str,
                 paths: dict[str, Path], tasks: object) -> None:
        if not re.fullmatch(r"\w+", row["model"]):
            raise ValueError(row["model"])
        self.row, self.scope, self.constraints, self.tasks = row, scope, constraints, tasks
        self.lean, self.lib, self.spock = paths["lean"], paths["build"] / "lib", paths["spock"]
        self.id = f"{index:03}"
        self.dir = paths["out"] / f"{self.id}_{Path(row['entry']).stem}_{row['model']}"
        self.dir.mkdir()
        (self.dir / "graph.json").write_bytes(graph)
        self.cpu, self.parts = 0.0, 1
        self.begun, self.proved, self.ended = 0.0, 0.0, 0.0
        self.why: list[str] = []
        self.stages: dict[str, float] = {}
        self.record: dict[str, object] = dict(
            entry=row["entry"], model=row["model"], method=row["method"], exclusions=scope, constraints=constraints,
            scope="full" if scope == "-" else "projected")
        start = {"trace": self.trace, "states": self.states, "pieces": self.states,
                 "symbolic": self.symbolic}
        self.task("start", [], start[row["method"]], 1e6)

    # Running

    def task(self, name: str, deps: list[str], run: object, cost: float = 0) -> None:
        def timed() -> bool:
            self.begun = self.begun or time.monotonic()
            try:
                return run()
            except Exception as e:  # a hint that cannot be made is no verdict
                self.why.append(f"{name}: {type(e).__name__}: {e}")
                return False
            finally:
                self.ended = time.monotonic()
                if name == "Proof":
                    self.proved = self.ended
        self.tasks.add(f"{self.id}:{name}", [f"{self.id}:{d}" for d in deps], timed, cost)

    def run(self, name: str, command: list[object]) -> str:
        with (self.dir / f"{name}.log").open("wb") as log:
            lean = subprocess.Popen([self.lean, "-j1", "-M12000", "-s262144", *command],
                                    cwd=self.dir, stdout=log, stderr=subprocess.STDOUT,
                                    env=dict(os.environ, LEAN_PATH=f"{self.dir}:{self.lib}"))
            limit = threading.Timer(PROOF_SECONDS, lean.kill)
            limit.start()
            _, status, usage = os.wait4(lean.pid, 0)
            limit.cancel()
            code = lean.returncode = os.waitstatus_to_exitcode(status)
        cpu = usage.ru_utime + usage.ru_stime
        self.cpu += cpu
        self.stages[name] = cpu
        said = (self.dir / f"{name}.log").read_text(errors="replace")
        if code != 0:
            line = said.strip().splitlines()[-1][:160] if said.strip() else ""
            self.why.append(f"{name}: {code} {line}")
            raise RuntimeError("Lean did not accept it")
        return said

    def module(self, name: str, deps: list[str], text: str, cost: float = 1e7) -> None:
        """Compile a file once its needs are met. Those that finish a model go first."""
        def compile_() -> bool:
            (self.dir / f"{name}.lean").write_text(text)
            self.run(name, ["-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"])
            return True
        self.task(name, deps, compile_, cost)

    def hint(self, name: str, *args: object) -> str:
        (self.dir / "Run.lean").write_text("import V11Hint\ndef main := F0.V11.Hint.main\n")
        return self.run(name, ["--run", "Run.lean", *map(str, args)])

    def seats(self, depth: int, first: int, count: int) -> bool:
        self.hint(f"slots{first}", "slots", "graph.json", self.row["model"], depth, first, count)
        return True

    # Statements

    BOUND = "theorem bound : Bound graph model scope program := ⟨kernel_rfl%, kernel_rfl%⟩\n"
    BOUNDC = "theorem bound : BoundC graph model scope context := ⟨kernel_rfl%, kernel_rfl%⟩\n"

    def subject(self) -> str:
        model = self.row["model"]
        text = f"""
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {v11["coverage"](self.scope)}
def program : Program := program% "graph.json" "{model}"
"""
        if self.constraints != "-":
            text += f'def context : Context := ⟨program, filters% "graph.json" "{model}"⟩\n'
        return text

    def statement(self, outcome: str) -> str:
        """The one statement of v1.1, with everything the source sets that it does not cover."""
        slots = [] if self.constraints == "-" else self.constraints.split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        return (f"Claim graph model ({v11['settings'](self.scope)}) [{named}] (pendingOf graph model) "
                f"({outcome})")

    def result(self, says: str, outcome: str, proof: str) -> str:
        return (f"\n/-- {says} -/\ntheorem result : {self.statement(outcome)} :=\n"
                f"  claim (coverage := scope) kernel_rfl% ({proof})\n")

    def audit(self, outcome: str, needs: list[str], extra: str = "") -> None:
        names = ", ".join(f"``{n}" for n in ["SourceStatementV11.claim", "F0.V11.prepare",
                                              "F0.V11.readC", "F0.V11.Program.look", *needs])
        self.module("ProofAudit", ["Proof"], f"""import Proof
import V11FastAudit
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : {self.statement(outcome)} := _root_.result
{extra}#eval auditFast `result [{names}] "result"
""")

    # Methods

    def trace(self) -> bool:
        """The engine's counterexample, checked in spans of steps."""
        engine["report"](self.spock, ROOT / self.row["entry"], self.row["model"], self.dir)
        lines = self.hint("hints", "trace", "graph.json", self.row["model"], "report.json")
        found = {x[0]: x[1:] for x in (line.split("\t") for line in lines.splitlines())}
        if found["scope"][0] != self.scope:
            raise ValueError(("scope differs from the ledger", found["scope"]))
        if (found["constraints"][0] or "-") != self.constraints:
            raise ValueError(("constraints differ from the ledger", found["constraints"]))
        steps = int(found["trace"][0]) - 1
        places = json.loads((self.dir / "places.json").read_text())
        self.record.update(states=steps + 1, failure=":".join(map(str, json.loads(found["trace"][1]))))
        data = f"""import V11Span
import V11Cert
{BASE}{HEADER}{self.subject()}
/-- Last state first. -/
def trace : List V := trace% "cert.json"
def failure : SourceSem.Failure := failure% "cert.json"
"""

        def span(i: int, n: int) -> str:
            return f"theorem span{i} : Span program trace {i} {n} := span (ns := {places[i:i + n]}) kernel_rfl%\n"
        cuts = [(i, min(SPAN, steps - i)) for i in range(0, steps, SPAN)]
        joined = "span0" if cuts else "Span.none"  # an initial state can fail
        for i, n in cuts[1:]:
            joined = f"(Span.join (n := {i}) (k := {n}) {joined} span{i})"
        under = self.constraints != "-"
        checked = f"(n := {steps}) bound {joined} kernel_rfl% kernel_rfl%"
        bound = self.BOUNDC if under else self.BOUND
        proof = self.result("The engine's trace is a violation: it starts, steps and fails as stated.",
                            ".violation trace failure", f"replayedC {checked} kernel_rfl%" if under
                            else f"violationC_of_violation (replayed {checked})")
        self.parts = max(1, len(cuts))
        if len(cuts) <= 2:
            self.module("Proof", ["start"], data + bound + "".join(span(*c) for c in cuts) + proof)
        else:
            self.module("Data", ["start"], data)
            self.module("Loaded", ["Data"], f"import Data\n{HEADER}\n{bound}", 2)
            for i, n in cuts:
                self.module(f"Span{i}", ["Data"], f"import Data\n{HEADER}{span(i, n)}", 1)
            self.module("Proof", ["Loaded", *(f"Span{i}" for i, _ in cuts)],
                        "import Loaded\n" + "".join(f"import Span{i}\n" for i, _ in cuts) + HEADER + proof)
        self.audit(".violation trace failure", ["F0.V11.replayedC" if under else "F0.V11.replayed"],
                   'example : trace = (trace% "cert.json") := rfl\n'
                   'example : failure = (failure% "cert.json") := rfl\n')
        self.record["claims"] = "violation"
        return True

    def table(self, verb: str = "table") -> tuple[int, float, str]:
        """The engine's states as a table. Returns their number, a guess at kernel seconds and,
        for the verb `rule`, the symbolic rule."""
        why = engine["states"](self.spock, ROOT / self.row["entry"], self.row["model"], self.dir)
        if why:
            raise RuntimeError(why)
        capped(self.dir / "engine.json")
        lines = self.hint("table", verb, "graph.json", self.row["model"], "engine.json")
        found = {x[0]: x[1:] for x in (line.split("\t") for line in lines.splitlines())}
        if found["scope"][0] != self.scope:
            raise ValueError(("scope differs from the ledger", found["scope"]))
        if (found["constraints"][0] or "-") != self.constraints:
            raise ValueError(("constraints differ from the ledger", found["constraints"]))
        count, starts, micros = map(int, found["table"])
        self.record.update(states=count, starts=starts, failure="-")
        return count, count * micros / 1000 * KERNEL_RATE, found.get("rule", [""])[0]

    def states(self) -> bool:
        """The engine's reachable set, checked for closure slice by slice."""
        count, seconds, _ = self.table()
        depth = 0
        while depth < 10 and seconds / 2 ** depth > PART_SECONDS and count > 2 ** (depth + 4):
            depth += 1
        slices = v11["turns"](depth)
        inner = [at for d in reversed(range(depth)) for at in v11["turns"](d)]
        self.parts = len(slices)
        each = seconds / len(slices)
        under = self.constraints != "-"
        verb, space, of = ("slicec", "FastC", "context") if under else ("slice", "Fast", "program")
        self.module("Data", ["start"], f"import V11Slice\n{BASE}{FAST}"
                    f"{self.subject()}\ntable \"cert.json\"\n", 1e5)
        loaded = "Loaded"
        if self.row["method"] == "pieces":
            loaded = "Bounded"  # `pieces` adds it, and `Proof` waits for it
            self.task("pieces", ["start"], self.pieces, 1e5)
        else:
            self.module(loaded, ["Data"],
                        f"import Data\n{HEADER}\n{self.BOUNDC if under else self.BOUND}", 1e4)
        batches = min(JOBS, len(slices))
        firsts = [i * len(slices) // batches for i in range(batches + 1)]
        for a, b in zip(firsts, firsts[1:]):
            self.task(f"slots{a}", ["start"], lambda a=a, b=b: self.seats(depth, a, b - a), 1e4)
            for i in range(a, b):
                self.module(f"Slice{i}", ["Data", f"slots{a}"],
                            f'import Data\n{FAST}\n{verb} "slots_{slices[i]}.json" "{slices[i]}"\n',
                            each)
        joins = "".join(f"theorem c_{at} : {space}.Covered {of} t_ t_{at} := "
                        f"{space}.Covered.node c_{at}0 s_{at} c_{at}1\n" for at in inner)
        self.module("Proof", [loaded, *(f"Slice{i}" for i in range(len(slices)))],
                    f"import {loaded}\n" + "".join(f"import Slice{i}\n" for i in range(len(slices))) + FAST + f"""
{joins}
theorem first : {"FastC.starts context t_" if under else "hits t_ program.starts"} (starts% "starts.json") = true :=
  kernel_rfl%
""" + self.result("No reachable state fails, within the stated scope and constraints.", ".safe",
                  "FastC.safe bound first c_" if under else "safeC_of_safe (Fast.safe bound first c_)"))
        self.audit(".safe", [f"F0.V11.{space}.safe"])
        self.record["claims"] = "safe"
        return True

    def pieces(self) -> bool:
        """Load in pieces: the initial states are more work than one kernel term can hold."""
        model = self.row["model"]
        lines = self.hint("cuts", "pieces", "graph.json", model, LOAD_PIECES).splitlines()
        cuts = [tuple(map(int, x.split("\t")[1:])) for x in lines if x.startswith("piece\t")]
        header = HEADER + "open F0.V11.Loads\n"
        source = f'"graph.json" "{model}"'
        self.module("Choice", ["Data"], f"""import Data
import V11Load
{header}
/-- What `init` gives, in its own order. -/
def raw : List V := raw% {source}
def choice : Choice := choice% {source}
theorem first_choice : focus program.prog budget [] [] (.call (initPlace% {source}) []) =
    some choice := kernel_rfl%
theorem around : Around graph model program (initPlace% {source}) := fun _ => kernel_rfl%
""", 1e5)
        for x, (i, n, a, k) in enumerate(cuts):
            self.module(f"Piece{x}", ["Choice"], f"""import Choice
{header}
theorem p{x} : Piece program.prog choice raw {i} {n} {a} {k} := piece kernel_rfl%
""", 1e3)
        joins, last = [], "p0"
        for x, (i, n, a, k) in enumerate(cuts[1:], 1):
            joins.append(f"theorem j{x} : Piece program.prog choice raw 0 {i + n} 0 {a + k} :=\n"
                         f"  Piece.join (i := 0) (a := 0) (n := {i}) (k := {a}) "
                         f"(n' := {n}) (k' := {k}) {last} p{x}\n")
            last = f"j{x}"
        self.module("Bounded", [f"Piece{x}" for x in range(len(cuts))],
                    "".join(f"import Piece{x}\n" for x in range(len(cuts))) + header + "".join(joins) + f"""
theorem bound : Bound graph model scope program :=
  Loads.bound (raw := raw) around (ran first_choice {last} kernel_rfl% kernel_rfl%)
    kernel_rfl% kernel_rfl% kernel_rfl%
""", 1e6)
        return True

    def symbolic(self) -> bool:
        """The v1.0.1 symbolic proof, carried over by agreement on the engine's states."""
        count, seconds, rule = self.table("rule")
        depth = 0
        while depth < 5 and count > 100 * 2 ** depth:
            depth += 1
        slices = v11["turns"](depth)
        inner = [at for d in reversed(range(depth)) for at in v11["turns"](d)]
        self.parts = len(slices)
        self.task("slots", ["start"], lambda: self.seats(depth, 0, len(slices)), 1e5)
        space, bridge = {"scatter": ("Scatter", "scatter_kernel context layout"),
                         "timer": ("Timer", "timer_kernel")}[rule]
        header = HEADER + "open F0.V11.Induct\n"
        self.module("Data", ["start"], f"""import V11Induct
{BASE}{header}{self.subject()}
theorem reads : (F0.Canonical.read graph model).toOption.isSome = true := kernel_rfl%
def context : F0.Canonical.Context := (F0.Canonical.read graph model).toOption.get reads
def layout : TupleProof.{space}.Layout := {rule}Layout% "graph.json" "{self.row["model"]}"

/-- The v1.0.1 rule's own equations, for every row. -/
theorem bridge : TupleProof.{space}.Bridge layout context := by {bridge}
def steps : Steps context := {rule} bridge
rows "cert.json"
""", 1e5)
        self.module("Loaded", ["Data"], f"""import Data
{header}
{self.BOUND}theorem old : F0.Canonical.Bound graph model scope context := ⟨kernel_rfl%, kernel_rfl%⟩

/-- The v1.0.1 symbolic proof. No state is listed. -/
theorem prior : F0.Canonical.Safe graph model scope := TupleProof.{space}.establish old bridge
""", 1e4)
        for i, at in enumerate(slices):
            self.module(f"Slice{i}", ["Data", "slots"], f'import Data\n{header}\nrowslice '
                        f'"slots_{at}.json" "{at}"\n', seconds / len(slices))
        joins = "".join(f"theorem c_{at} : Covered steps program t_ t_{at} := "
                        f"Covered.node c_{at}0 s_{at} c_{at}1\n" for at in inner)
        self.module("Proof", ["Loaded", *(f"Slice{i}" for i in range(len(slices)))],
                    "import Loaded\n" + "".join(f"import Slice{i}\n" for i in range(len(slices))) +
                    header + f"""
{joins}
/-- Both versions take the same steps on everything v1.0 reaches. -/
theorem agreed : Agrees graph model scope :=
  agrees old bound prior steps (ns := (starts% "starts.json")) kernel_rfl% c_
""" + self.result("So the v1.0.1 proof holds of v1.1 as well.", ".safe",
                  "safeC_of_safe (agreed.safe_iff.mp prior)"))
        self.audit(".safe",
                   ["F0.Canonical.read", "F0.V11.Induct.agrees",
                    f"TupleProof.{space}.establish"],
                   "example : Agrees graph model scope := _root_.agreed\n")
        self.record["claims"] = "safe"
        return True

    def finish(self) -> dict[str, str]:
        ok = self.tasks.done.get(f"{self.id}:ProofAudit") is True
        (self.dir / "stages.tsv").write_text(
            "".join(f"{name}\t{s:.2f}\n" for name, s in self.stages.items()))
        self.record.update(outcome=self.record.get("claims", "-") if ok else "loaded",
                           audit_roots=int(ok), parts=self.parts, cpu_s=f"{self.cpu:.1f}",
                           proved_s=f"{self.proved - self.begun:.1f}" if ok else "-",
                           wall_s=f"{self.ended - self.begun:.1f}",
                           detail="-" if ok else "; ".join(self.why)[:300] or "not proved")
        return {k: str(self.record.get(k, "-")) for k in FIELDS}


def main() -> None:
    names = ("build", "out", "lean", "dump", "spock")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:6], strict=True)}
    wanted = set(sys.argv[6:])
    rows = v11["table"](HERE / "models.tsv")
    ledger = {(r["entry"], r["model"]): r for r in v11["table"](FRONTEND / "v11/v11_coverage.tsv")}
    chosen = [r for r in rows if r["method"] not in ("-", "kept") and
              (not wanted or f"{Path(r['entry']).stem}::{r['model']}" in wanted)]
    if wanted and len(chosen) != len(wanted):
        raise ValueError(f"not in models.tsv, or not run because of the cap of {CAP} states")
    paths["out"].mkdir(parents=True)
    graphs = v11["export"](paths["dump"])
    tasks = v11["Tasks"](JOBS)
    cases = [Case(i, r, graphs[r["entry"]], ledger[r["entry"], r["model"]]["exclusions"],
                  ledger[r["entry"], r["model"]]["constraints"], paths, tasks) for i, r in enumerate(chosen)]
    start = time.monotonic()
    tasks.run()
    results = [c.finish() for c in cases]
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(results)
    for r in results:
        print(*(r[k] for k in ("outcome", "scope", "states", "parts", "proved_s", "wall_s", "cpu_s")),
              f"{Path(r['entry']).stem}::{r['model']}", r["detail"])
    print(dict(Counter((r["outcome"], r["scope"]) for r in results)))
    print(f"wall {time.monotonic() - start:.0f}s, Lean CPU {sum(c.cpu for c in cases):.0f}s")
    raise SystemExit(any(r["outcome"] == "loaded" for r in results))


if __name__ == "__main__":
    main()
