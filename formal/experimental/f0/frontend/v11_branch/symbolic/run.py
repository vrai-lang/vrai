"""Check one requested source with no inputs beyond the graph and model name."""
from __future__ import annotations

import json
import os
import re
import subprocess
import sys
from dataclasses import dataclass
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[5]
FRONTEND = HERE.parents[1]
sys.path.insert(0, str(FRONTEND / "v11_sym"))
from slots import MEMORY  # noqa: E402


@dataclass(frozen=True)
class Lane:
    build: Path
    out: Path
    lean: Path
    dump: Path

    def invoke(self, directory: Path, *args: str) -> str:
        env = dict(os.environ, LEAN_PATH=f"{directory}:{self.out}:{self.build / 'lib'}")
        proc = subprocess.run([self.lean, "-j1", f"-M{MEMORY}", "-s262144", "-DwarningAsError=true", *args],
                              cwd=directory, env=env, timeout=600, text=True,
                              stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if proc.returncode:
            raise SystemExit(f"{args} failed in {directory}\n{proc.stdout}")
        return proc.stdout

    def compile(self, directory: Path, name: str, text: str) -> str:
        (directory / f"{name}.lean").write_text(text)
        log = self.invoke(directory, "-o", f"{name}.olean", f"{name}.lean")
        (directory / f"{name}.log").write_text(log)
        return log

    def library(self) -> None:
        self.out.mkdir(parents=True)
        for path in [FRONTEND / "v11_past/V11Past.lean", HERE / "FairReach.lean", HERE / "BranchInduct.lean",
                     HERE / "FairReachCert.lean", HERE / "FairReachSearch.lean"]:
            self.compile(self.out, path.stem, path.read_text())
            print(f"built {path.stem}", flush=True)

    def prove(self, directory: Path, entry: str, model: str) -> str:
        directory.mkdir()
        data = subprocess.run([self.dump, entry], cwd=ROOT, check=True, timeout=60, stdout=subprocess.PIPE)
        (directory / "source.json").write_bytes(data.stdout)
        proposal = self.invoke(directory, "--run", str(HERE / "Probe.lean"), "source.json", model).strip()
        if proposal in {"unsupported", "open"}:
            return proposal
        match = re.fullmatch(r"(\d+) (\d+) (true|false)", proposal)
        if not match:
            raise SystemExit(f"unexpected proposal {proposal!r}")
        position, index, verdict = match.groups()
        name = json.dumps(model, ensure_ascii=False)
        self.compile(directory, "Result", f"""import FairReachSearch
import CanonicalQuote
open F0.V11 FairReach
set_option Elab.async false
set_option maxRecDepth 65536
def graph : Surface.Graph := inputGraph% "source.json"
def question : Question := question% "source.json" {name}
def evidence : Evidence := proposal% "source.json" {name}
theorem source : readQuestion graph {name} = some question := kernel_rfl%
theorem accepted : accepts question evidence = true := kernel_rfl%
theorem result : Claim graph {name} ⟨{position}, {index}⟩ {verdict} := proved source accepted
""")
        audit = self.compile(directory, "Audit", """import Lean.Elab.Command
import Result
import V11Audit
#eval auditRoot `result [`F0.V11.FairReach.readQuestion, `F0.V11.FairReach.accepts,
  `F0.V11.FairReach.proved, `F0.V11.BranchInduct.covers] "result"
""")
        if "AUDIT result:" not in audit or "legacy 0/0, search 0/0" not in " ".join(audit.split()):
            raise SystemExit(f"missing proof audit: {audit}")
        return verdict


def lane() -> Lane:
    build, out, lean, dump = (Path(arg).resolve() for arg in sys.argv[1:5])
    result = Lane(build, out, lean, dump)
    result.library()
    return result


if __name__ == "__main__":
    runner = lane()
    source, selection = sys.argv[5:]
    print(source, selection, runner.prove(runner.out / "proof", source, selection))
