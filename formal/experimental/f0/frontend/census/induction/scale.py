"""Exercise the same induction rule on freshly exported scratch inputs."""
import os
from pathlib import Path
import subprocess
import sys

from run import HERE, proof

ENTRY = Path("spock/specs/simple.spock")
CONJUNCT = "all i: Proc { self.pc[i] in {B, Done} ==> self.x[i] == 1 }"

# Check the first real edge independently of the failed induction attempt.
EDGE = """
open F0.Canonical
def g := inputGraph% "BadWrite.json"
def c := (read g "five").toOption.get (by decide +kernel)
def firstFails (ctx : Context) : Bool :=
  match ctx.starts with
  | [v] => match ctx.edges v with
    | w::_ => decide (ctx.diagnostic v = .ok none) &&
      decide (ctx.diagnostic w = .ok (some (.predicateFalse 2)))
    | [] => false
  | _ => false
theorem reachableFailure : firstFails c = true := by decide +kernel
#print axioms reachableFailure
"""


def run(out: Path, lean: Path, dump: Path) -> None:
    d = out / "scale"
    d.mkdir()
    original = (HERE.parents[5] / ENTRY).read_text()

    def check(job: str, body: str, refusal: str = "") -> None:
        (d / f"{job}.lean").write_text(body)
        result = subprocess.run([lean, "-j1", "-s65536", "-M4096", "-DwarningAsError=true",
                                 "-o", f"{job}.olean", f"{job}.lean"], cwd=d,
                                env=dict(os.environ, LEAN_PATH=os.pathsep.join(map(str, [d, out / "lib"]))),
                                capture_output=True, text=True, timeout=120)
        log = result.stdout + result.stderr
        path = d / f"{job}.log"
        path.write_text(log)
        if refusal:
            if (result.returncode != 1 or log.count("error") != 1 or
                    "Tactic `rfl` failed" not in log or f"case {refusal}" not in log or
                    (d / f"{job}.olean").exists()):
                raise RuntimeError(path)
            print(job, "unresolved", refusal, flush=True)
        elif result.returncode:
            raise RuntimeError(path)
        else:
            print(job, log.strip(), flush=True)

    for job, old, new, refusal in [
        ("ScaleEight", "const N = 5;", "const N = 8;", ""),
        ("Weak", CONJUNCT, "true", "requests"),
        ("BadWrite", "self.x.update(p, 1)", "self.x.update(p, 0)", "actions"),
    ]:
        if original.count(old) != 1:
            raise ValueError(old)
        root = d / job
        target = root / ENTRY
        target.parent.mkdir(parents=True)
        target.write_text(original.replace(old, new))
        graph = subprocess.check_output([dump, ENTRY], cwd=root, timeout=15)
        (d / f"{job}.json").write_bytes(graph)
        check(job, proof(job, "five", ".full", "scatter"), refusal)

    check("CheckEdge", "import CanonicalQuote\nset_option maxRecDepth 65536\n"
          "set_option maxHeartbeats 24000000\n" + EDGE)
    check("InspectScale", "import ScaleEight\n" +
          (HERE / "Audit.lean.in").read_text().replace("@roots@", "``ScaleEight.safe"))


if __name__ == "__main__":
    run(*map(Path, sys.argv[1:]))
