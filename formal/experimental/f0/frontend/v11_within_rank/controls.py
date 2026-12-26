"""Compare constrained fair refinement with Spock and try invalid certificates."""
import json
from pathlib import Path
import subprocess
import sys

from confined import HERE, prove, run


def controls(lib: Path, out: Path, spock: Path, dump: Path) -> None:
    entry = str((HERE / "controls/cases.spock").relative_to(run.ROOT))
    for model, expected in {"admitted": "ok", "idle": "property", "blocked": "error",
                            "wrong_start": "property", "wrong_exit": "step_property",
                            "forward": "ok", "cycle": "property"}.items():
        result = subprocess.run([spock, "check", entry, "--model", model, "--no-cache", "--json"],
                                cwd=run.ROOT, capture_output=True, text=True, timeout=60)
        report = json.loads(result.stdout)
        if (result.returncode == 0) != (expected == "ok") or report["outcome"]["kind"] != expected:
            sys.exit(f"{model}: expected {expected}, got {report}")
        if model == "blocked" and "not machine closed" not in report["outcome"]["message"]:
            sys.exit(f"expected a failure of machine closure, got {report}")
        print(f"Spock {model}: {expected}")

    job = out / "admitted"
    prove(lib, job, dump, entry, "admitted")
    lean = run.check.compiler()
    run.compile_one(lean, lib, job, "Controls", (HERE / "Controls.lean").read_text())
    print("kernel rejected excluded continuations, unfair stutters, excluded bad steps and starts")
    prove(lib, out / "forward", dump, entry, "forward")
    run.compile_one(lean, lib, out / "forward", "Cycle", "import Data\n" + run.HEADER + """
def cycle := within% "graph.json" "cycle"
example : t.every (evidence.checksAt (onward cycle.base.steps.context) cycle) = false := kernel_rfl%
""")
    for model, expected in {"idle": "no ranking", "cycle": "no ranking", "blocked": "no fair continuation",
                            "wrong_start": "no closed set", "wrong_exit": "no closed set"}.items():
        try:
            run.propose(lean, lib, job, HERE / "ProposeWithin.lean", model)
        except run.check.Refusal as error:
            if expected not in str(error):
                raise
        else:
            sys.exit(f"{model}: unexpectedly found a certificate")
    entry = str((HERE.parent / "v11/controls/fair_refine/cases.spock").relative_to(run.ROOT))
    subprocess.run([spock, "check", entry, "--model", "constrained", "--no-cache"], cwd=run.ROOT, check=True)
    prove(lib, out / "constrained", dump, entry, "constrained")


if __name__ == "__main__":
    controls(*(Path(x).resolve() for x in sys.argv[1:]))
