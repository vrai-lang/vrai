"""Prove the toy model of `controls/relay.spock`, from its source to a `Claim`, and audit the root.

    python3 -B toy.py BUILD OUT LEAN DUMP

BUILD holds a library made by build.py. OUT must not exist yet. The certificate is
`controls/Relay.lean`, written by hand. The same certificate proves both sizes of the model.
"""
import os
import subprocess
import sys
import time
from pathlib import Path

import slots

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "controls/relay.spock"
LIMITS = {"relay_small": 10, "relay": 1000000}
HEADER = """set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 0
open F0.V11 F0.V11.Sym F0.V11.Loads SourceStatementV11 Relay
"""
STATEMENT = 'Claim graph model (.Full) [("constraints", 5)] (pendingOf graph model) (.safe)'


class Lean:
    def __init__(self, build: Path, lean: Path, dump: Path) -> None:
        self.lib, self.lean, self.dump = build / "lib", lean, dump

    def module(self, cwd: Path, name: str, text: str) -> tuple[int, str]:
        (cwd / f"{name}.lean").write_text(text)
        with slots.LEAN:
            r = subprocess.run([self.lean, "-j1", f"-M{slots.MEMORY}", "-s262144", "-DwarningAsError=true", "-o",
                                f"{name}.olean", f"{name}.lean"], cwd=cwd, text=True, stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600,
                               env=dict(os.environ, LEAN_PATH=f"{cwd}:{cwd.parent}:{self.lib}"))
        (cwd / f"{name}.log").write_text(r.stdout)
        return r.returncode, r.stdout

    def must(self, cwd: Path, name: str, text: str) -> None:
        code, said = self.module(cwd, name, text)
        if code:
            raise SystemExit(f"{cwd.name}/{name} must compile:\n{said[:3000]}")

    def graph(self, cwd: Path, text: str) -> None:
        """Decode a source and put its graph into a new directory."""
        cwd.mkdir()
        (cwd / "relay.spock").write_text(text)
        graph = subprocess.run([self.dump, "relay.spock"], cwd=cwd, capture_output=True, timeout=90)
        if graph.returncode:
            raise SystemExit(f"{cwd.name}: {graph.stderr.decode()}")
        (cwd / "graph.json").write_bytes(graph.stdout)


def data(model: str) -> str:
    at = f'"graph.json" "{model}"'
    return f"""import SymInduct
import SourceStatementV11
import CanonicalQuote
import Relay
{HEADER}
def graph : Surface.Graph := inputGraph% "graph.json"
def model : String := "{model}"
def scope : F0.Canonical.Coverage := .full

/-- No start is listed here, and none is anywhere else. -/
def context : Context := contextStub% {at}
def place : Nat := initPlace% {at}
def asked : List Filter := asked% {at}
"""


def proof(limit: int) -> str:
    return f"""import Data
{HEADER}
theorem around : AroundC graph model context place := aroundC asked kernel_rfl% fun _ => kernel_rfl%

theorem starts : startCheck context (hint {limit}) place [turnOnly] startCert pick = true :=
  kernel_rfl%

theorem steps : stepCheck context (hint {limit}) (stepCert {limit}) = true := kernel_rfl%

/-- No reachable state fails, within the stated scope and constraints. -/
theorem result : {STATEMENT} :=
  claim (coverage := scope) kernel_rfl% (Sym.safe (hint {limit}) around kernel_rfl% starts steps)
"""


def audit(root: str = "result", imports: str = "Proof") -> str:
    names = ", ".join(f"``{n}" for n in ("SourceStatementV11.claim", "F0.V11.prepare", "F0.V11.readC",
                                          "F0.V11.Program.look"))
    return f"""import {imports}
import SymAudit
import CanonicalQuote
{HEADER}
example : graph = (inputGraph% "graph.json") := rfl
example : {STATEMENT} := _root_.{root}
#eval auditSym `{root} [{names}] "{root}"
"""


def relay(lean: Lean, out: Path) -> None:
    """The certificate and its helpers, once for every directory under OUT."""
    lean.must(out, "Relay", (HERE / "controls/Relay.lean").read_text())


def prove(lean: Lean, out: Path, model: str) -> Path:
    cwd = out / model
    lean.graph(cwd, SOURCE.read_text())
    lean.must(cwd, "Data", data(model))
    start = time.monotonic()
    lean.must(cwd, "Proof", proof(LIMITS[model]))
    seconds = time.monotonic() - start
    lean.must(cwd, "ProofAudit", audit())
    print(f"proved {model}: {seconds:.1f}s,", (cwd / "Proof.olean").stat().st_size, "bytes")
    print((cwd / "ProofAudit.log").read_text().strip())
    return cwd


def main() -> None:
    build, out, lean, dump = (Path(x).resolve() for x in sys.argv[1:5])
    out.mkdir(parents=True)
    tool = Lean(build, lean, dump)
    relay(tool, out)
    for model in LIMITS:
        prove(tool, out, model)


if __name__ == "__main__":
    main()
