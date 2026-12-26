"""Positive, differential and refusal controls for experimental fair rank replay."""
import json
from pathlib import Path
import subprocess
import sys

from run import ROOT, HERE, check, compile_one, prove

CASES = HERE.parent / "v11/controls/fair_refine"


def controls(lib: Path, out: Path, spock: Path, dump: Path) -> None:
    entry = str((CASES / "cases.spock").relative_to(ROOT))
    job = out / "arrives"
    prove(lib, job, spock, dump, entry, "arrives")
    compile_one(check.compiler(), lib, job, "Controls", (HERE / "Controls.lean").read_text())
    print("kernel rejected changed fairness, rank, continuations, start and step")
    for model, expected in {"cycle": "property", "idle": "property", "strong_goal": "property",
                            "wrong_step": "step_property", "wrong_start": "property", "trapped": "error"}.items():
        result = subprocess.run([spock, "check", entry, "--model", model, "--no-cache", "--json"],
                                cwd=ROOT, capture_output=True, text=True, timeout=60)
        report = json.loads(result.stdout)
        if result.returncode == 0 or report["outcome"]["kind"] != expected:
            sys.exit(f"{model}: expected {expected}, got {report}")
        print(f"Spock {model}: {expected}")
    # Two requests, including one goal per process.
    prove(lib, out / "every", spock, dump, str((CASES / "procs.spock").relative_to(ROOT)), "every")
    try:
        prove(lib, out / "constrained", spock, dump, entry, "constrained")
    except check.Refusal as error:
        if "no selected fair request" not in str(error):
            raise
    else:
        sys.exit("constrained request unexpectedly proved")
    print("constrained request stayed open")


if __name__ == "__main__":
    controls(*(Path(x).resolve() for x in sys.argv[1:]))
