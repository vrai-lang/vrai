"""Bound kernel memory by checking disjoint consecutive slices of one closure."""
import json
import os
from pathlib import Path
import subprocess
import re

import run

OPTIONS = """namespace Job
open Frontend.BoundFinite F0.Canonical
set_option Elab.async false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000
"""


def _replay(d: Path, model: str, scope: str, size: int):
    def build(name, content):
        (d / f"{name}.lean").write_text(content)
        with (d / f"{name}.log").open("w") as log:
            subprocess.run([run.LEAN, "-j1", "-s65536", "-M4096", "-DwarningAsError=true",
                            "-o", name + ".olean", name + ".lean"], cwd=d,
                           env=dict(os.environ, LEAN_PATH=f"{d}:{run.OUT}/lib"),
                           check=True, timeout=120, stdout=log, stderr=subprocess.STDOUT)

    build("Subject", "import Chunks\n" + OPTIONS + f"""
def subject : Surface.Graph := inputGraph% "graph.json"
def model := {json.dumps(model)}
def scope : Coverage := {scope}
def witness : Frontend.Finite.Witness := readCandidate%
def slots : List (List Nat) := slots%
theorem size : witness.states.length = {size} := by decide +kernel
end Job
""")
    imports = []
    proof = ""
    for i in range(0, size, 24):
        n = min(size - i, 24)
        build(f"Part{i}", "import Subject\n" + OPTIONS + f"""
#time theorem part{i} : piece subject model witness.states slots {i} {n} = true := by decide +kernel
end Job
""")
        imports.append(f"import Part{i}\n")
        proof = f"(combine (n := {i}) (k := {n}) {proof} part{i})" if i else "part0"
    build("Replay", "".join(imports) + OPTIONS + f"""
#time theorem verified : Safe subject model scope :=
  canonical (w := witness) (finish (n := {size}) (slots := slots) (by decide +kernel)
    {proof} (by decide +kernel))
#time theorem rejects : (controls subject model scope witness &&
    !fast subject model scope witness [] &&
    !fast subject model scope witness ([witness.states.length] :: slots.drop 1)) = true := by decide +kernel
end Job
""")

def replay(d: Path, model: str, scope: str, size: int):
    try:
        _replay(d, model, scope, size)
    except subprocess.TimeoutExpired:
        return "resource", "Replay slice timeout"
    except subprocess.CalledProcessError as exc:
        log = (d / Path(exc.cmd[-1]).with_suffix(".log")).read_text(errors="replace")
        if "excessive memory consumption" in log or "maximum number of heartbeats" in log:
            return "resource", "Replay slice limit"
        raise
    return None


def proof_ms(d: Path, size: int) -> int:
    total = 0
    for i in range(0, size, 24):
        elapsed, = re.findall(r"^time: (\d+)ms$", (d / f"Part{i}.log").read_text(), re.M)
        total += int(elapsed)
    return total
