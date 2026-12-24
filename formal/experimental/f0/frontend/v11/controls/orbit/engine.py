"""Compare the certificates of a `controls` run with the Rust engine. Observed evidence, never a verdict.

    python3 -B engine.py OUT SPOCK

OUT is the directory of a finished run of orbit.py. The engine explores one state of each orbit, so its
`distinct` is the number of representatives.
"""

import json
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1]))

from prove import ROOT

KINDS = {"false": "invariant", "deadlock": "deadlock", "step": "error"}


def main() -> None:
    if len(sys.argv) != 3:
        raise SystemExit(__doc__)
    out, spock = (Path(x).resolve() for x in sys.argv[1:])
    bad = same = 0
    for path in sorted(out.glob("*/orbit.json")):
        cert = json.loads(path.read_text())
        source = next((path.parent / "src/spock/specs").glob("*.spock"))
        r = subprocess.run(
            [spock, "check", source, "--model", cert["model"], "--json", "--no-cache"],
            check=False,
            cwd=ROOT,
            capture_output=True,
            text=True,
            timeout=120,
        )
        report = json.loads(r.stdout)
        kind, trace = report["outcome"]["kind"], len(report["trace"])
        failure = cert["failure"]
        good = (
            kind == "ok" and report["distinct"] == len(cert["reps"])
            if failure is None
            else kind == KINDS[failure[0]] and trace == len(cert["trace"])
        )
        same, bad = same + good, bad + (not good)
        ours = (
            f"safe, {len(cert['reps'])} representatives"
            if failure is None
            else f"{failure}, {len(cert['trace'])} states"
        )
        print(
            path.parent.name,
            "same" if good else "DIFFERS",
            ours,
            f"engine: {kind}, {report['distinct']} distinct, trace {trace}",
            sep="\t",
        )
    print(f"{same} of {same + bad} certificates agree with the engine")
    raise SystemExit(bool(bad) or not same)


if __name__ == "__main__":
    main()
