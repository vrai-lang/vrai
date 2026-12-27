"""Both positive controls must reach the statement through the installed selector."""
import json
from pathlib import Path
import subprocess
import sys

if not __debug__:
    sys.exit("spec ranking controls require assertions")

from ranked import HERE, ROOT


def run(binary: Path) -> None:
    for entry, model in ((str((HERE / "controls/countdown.spock").relative_to(ROOT)), "countdown"),
                         ("spock/specs/ewd998.spock", "small_live")):
        result = subprocess.run([binary, "check", entry, "--model", model, "--experimental-source-certificate"],
                                cwd=ROOT, capture_output=True, text=True, timeout=3600)
        print(result.stdout, result.stderr, flush=True)
        result.check_returncode()
        proof = json.loads(result.stdout)["result"]
        assert proof["status"] == "verified-full-constrained"
        assert proof["receipt"]["statement"] == "SpecRankStatementV11.Claim"
        assert proof["receipt"]["invariants"] == "declared"
        assert proof["spec_rank"]["digest"] == proof["receipt"]["request"]
        assert proof["spec_rank"]["index"] == 0
        assert proof["spec_rank"]["property"] == (None if model == "countdown" else [11, [1, "liveness"]])


if __name__ == "__main__":
    run(Path(sys.argv[1]).resolve())
