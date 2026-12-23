"""Prove v1.1 models safe by symbolic induction, without listing a state.

    python3 -B prove.py BUILD OUT LEAN DUMP [FILE::MODEL ...]

BUILD holds a library made by build.py. OUT must not exist yet. `SymHint` proposes the skeleton, the
predicates and the case analysis, and the kernel decides. Every result is a
`SourceStatementV11.Claim`. A model counts only if its proof and its audit both compile. Without names,
every model of targets.tsv runs, one after the other.
"""
import csv
import hashlib
import os
import re
import runpy
import subprocess
import sys
import threading
import time
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
ROOT = HERE.parents[4]
v11 = runpy.run_path(str(FRONTEND / "v11/prove.py"))
# The corpus sources and graphs, as every lane pins them.
PINS = {r["entry"]: r for r in v11["table"](FRONTEND.parent / "census/files.tsv")}
MEMORY = 2000  # MB for each process that checks a proof
SECONDS = 1800
FIELDS = ("entry model outcome scope exclusions constraints states cells facts predicates hint_s kernel_s cpu_s "
          "peak_mb cert_kb audit_roots detail").split()
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11 F0.V11.Sym F0.V11.Loads SourceStatementV11
"""


class Model:
    """One row of targets.tsv in a directory of its own."""

    def __init__(self, row: dict[str, str], paths: dict[str, Path]) -> None:
        if not re.fullmatch(r"\w+", row["model"]):
            raise ValueError(row["model"])
        self.row, self.paths = row, paths
        self.dir = paths["out"] / f"{Path(row['entry']).stem}_{row['model']}"
        self.dir.mkdir()
        self.cpu, self.peak = 0.0, 0.0
        self.record: dict[str, object] = dict(
            entry=row["entry"], model=row["model"], exclusions=row["exclusions"], constraints=row["constraints"],
            states=row["states"], scope="full" if row["exclusions"] == "-" else "projected", outcome="-",
            audit_roots=0, detail="-")

    def graph(self, entry: str, name: str) -> None:
        done = subprocess.run([self.paths["dump"], entry], cwd=ROOT, capture_output=True, timeout=90)
        if done.returncode:
            raise RuntimeError(f"{entry}: {done.stderr.decode()[:300]}")
        pin = PINS.get(entry)
        found = (hashlib.sha256((ROOT / entry).read_bytes()).hexdigest(),
                 hashlib.sha256(done.stdout.splitlines()[0]).hexdigest())
        if pin and found != (pin["source_sha256"], pin["graph_sha256"]):
            raise ValueError(f"hash drift: {entry}")
        (self.dir / name).write_bytes(done.stdout)

    def run(self, name: str, command: list[object], memory: int) -> str:
        """Run Lean, or a program, and record its CPU time and its peak memory."""
        with (self.dir / f"{name}.log").open("wb") as log:
            lean = subprocess.Popen([self.paths["lean"], "-j1", f"-M{memory}", "-s262144", *command], cwd=self.dir,
                                    stdout=log, stderr=subprocess.STDOUT,
                                    env=dict(os.environ, LEAN_PATH=f"{self.dir}:{self.paths['build'] / 'lib'}"))
            limit = threading.Timer(SECONDS, lean.kill)
            limit.start()
            _, status, usage = os.wait4(lean.pid, 0)
            limit.cancel()
            lean.returncode = os.waitstatus_to_exitcode(status)
        seconds = usage.ru_utime + usage.ru_stime
        peak = usage.ru_maxrss / (1 << 20 if sys.platform == "darwin" else 1 << 10)
        self.cpu, self.peak = self.cpu + seconds, max(self.peak, peak)
        said = (self.dir / f"{name}.log").read_text(errors="replace")
        with (self.dir / "stages.tsv").open("a") as f:
            f.write(f"{name}\t{seconds:.2f}\t{peak:.0f}\n")
        if lean.returncode:
            raise RuntimeError(f"{name}: {lean.returncode} {said.strip()[-600:]}")
        return said

    def module(self, name: str, text: str) -> str:
        (self.dir / f"{name}.lean").write_text(text)
        return self.run(name, ["-DwarningAsError=true", "-o", f"{name}.olean", f"{name}.lean"], MEMORY)

    def statement(self) -> str:
        slots = [] if self.row["constraints"] == "-" else self.row["constraints"].split(",")
        named = ", ".join('("{}", {})'.format(*x.split("@")) for x in slots)
        return (f"Claim graph model ({v11['settings'](self.row['exclusions'])}) [{named}] (pendingOf graph model) "
                "(.safe)")

    def hint(self) -> None:
        """Write the certificate. This process is untrusted, and no proof depends on how it ran."""
        self.graph(self.row["entry"], "graph.json")
        source, model = "graph.json", self.row["model"]
        if self.row["hint"] != "-":
            path, model = self.row["hint"].split("::")
            source = "hint_graph.json"
            self.graph(str((HERE / path).relative_to(ROOT)), source)
        (self.dir / "Run.lean").write_text("import SymHint\ndef main := F0.V11.Sym.Make.main\n")
        options = [] if self.row["options"] == "-" else self.row["options"].split()
        before = self.cpu
        said = self.run("hint", ["--run", "Run.lean", "graph.json", self.row["model"], source, model, "cert.json",
                                 *options], 12000)
        sizes = next(x.split("\t") for x in said.splitlines() if x.startswith("cells\t"))
        self.record.update(zip(sizes[::2], sizes[1::2]), hint_s=f"{self.cpu - before:.1f}",
                           cert_kb=(self.dir / "cert.json").stat().st_size // 1000)

    def prove(self) -> None:
        self.hint()
        model, before = self.row["model"], self.cpu
        at = f'"graph.json" "{model}"'
        self.module("Data", f"""import SymRead
import SourceStatementV11
import CanonicalQuote
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := {v11["coverage"](self.row["exclusions"])}

/-- No start is listed here, and no state is anywhere else. -/
def context : Context := contextStub% {at}
def place : Nat := initPlace% {at}
def asked : List Filter := asked% {at}

/-- The skeleton of the states and the predicates that they satisfy. -/
def hint : Hint := sym% "cert.json" "hint"
def startFrames : List Frame := sym% "cert.json" "startFrames"
def start : Cert Landing := sym% "cert.json" "start"
def pick : List Pick := sym% "cert.json" "pick"
def step : StepCert := sym% "cert.json" "step"
""")
        self.module("Loaded", f"""import Data
{HEADER}
theorem around : AroundC graph model context place := aroundC asked kernel_rfl% fun _ => kernel_rfl%
theorem same_scope : context.base.scope = scope := kernel_rfl%
""")
        self.module("Start", f"""import Data
{HEADER}
theorem starts : startCheck context hint place startFrames start pick = true := kernel_rfl%
""")
        self.module("Step", f"""import Data
{HEADER}
theorem steps : stepCheck context hint step = true := kernel_rfl%
""")
        self.module("Proof", f"""import Loaded
import Start
import Step
{HEADER}
/-- No reachable state fails, within the stated scope and constraints. -/
theorem result : {self.statement()} :=
  claim (coverage := scope) kernel_rfl% (Sym.safe hint around same_scope starts steps)
""")
        self.record["kernel_s"] = f"{self.cpu - before:.1f}"
        names = ", ".join(f"``{n}" for n in ("SourceStatementV11.claim", "F0.V11.prepare", "F0.V11.readC",
                                              "F0.V11.Program.look"))
        self.module("ProofAudit", f"""import Proof
import SymAudit
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : {self.statement()} := _root_.result
#eval auditSym `result [{names}] "result"
""")
        self.record.update(outcome="safe", audit_roots=1)

    def attempt(self) -> dict[str, object]:
        try:
            self.prove()
        except (RuntimeError, ValueError, subprocess.SubprocessError) as e:
            self.record.update(outcome="open", detail=" ".join(str(e).split())[-400:])
        self.record.update(cpu_s=f"{self.cpu:.1f}", peak_mb=f"{self.peak:.0f}")
        return {k: self.record.get(k, "-") for k in FIELDS}


def main() -> None:
    names = ("build", "out", "lean", "dump")
    paths = {k: Path(x).resolve() for k, x in zip(names, sys.argv[1:5], strict=True)}
    wanted = set(sys.argv[5:])
    rows = v11["table"](HERE / "targets.tsv")
    chosen = [r for r in rows if not wanted or f"{Path(r['entry']).stem}::{r['model']}" in wanted]
    if wanted and len(chosen) != len(wanted):
        raise SystemExit("not in targets.tsv")
    paths["out"].mkdir(parents=True)
    start, failed = time.monotonic(), False
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for row in chosen:
            record = Model(row, paths).attempt()
            writer.writerow(record)
            f.flush()
            failed |= record["outcome"] != "safe"
            print(*(f"{k}={record[k]}" for k in FIELDS[2:]), f"{Path(row['entry']).stem}::{row['model']}", flush=True)
    print(f"wall {time.monotonic() - start:.0f}s")
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
