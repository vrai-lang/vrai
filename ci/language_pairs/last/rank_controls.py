"""Experimental projected rankings. A failed decrease is compatible with eventual success."""
import os
from pathlib import Path
import subprocess
import tempfile

from cases import BIN, CLI, DUMPS
from inventory import require
from rank_evidence import ENTRY, validate_rank_pair
from run import collect, digest, invoke
from validate import CORPUS, observation


def projected(model: str, log: Path) -> dict:
    case = collect(ENTRY, model, log)
    observation(case, ENTRY, model)
    return case


def projected_pair(log: Path) -> None:
    decreasing = projected("decreasing", log)
    constant = projected("constant_rank", log)
    validate_rank_pair(decreasing, constant)
    for case in (decreasing, constant):
        record = case["answer"][1]
        result = record["result"]
        print(record["model"], result["projected_rank"], result["scope"], flush=True)


def main() -> None:
    # The CLI receipt identifies the obligation, but does not expose the path. Keep the
    # independent kernel controls on the very same program modulo the model name.
    source = Path(ENTRY).read_text()
    original = (CLI.parent / "v11/controls/ranking_eventually.spock").read_text()
    require(source == original.replace("model constant {", "model constant_rank {"), "kernel fixture drift")
    for binary in [BIN, *DUMPS]:
        print(binary, digest(binary), flush=True)
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        projected_pair(log)

        # Make the goal unreachable. The ordinary check must now refute the named property.
        missed = Path(tmp) / "missed.spock"
        missed.write_text(source.replace("self.n == 2", "self.n == 3"))
        code, stock = invoke([BIN, "check", str(missed), "--model", "constant_rank", "--json", "--no-cache"])
        require(code == 1 and stock["outcome"] == dict(kind="property", name="State::finishes")
                and stock["unchecked"] == [], stock)
        print("unreachable goal", stock["outcome"], flush=True)

    # Reuse the CLI's sealed Lean library. V11RankingControls checks reachability
    # separately from strict decrease, rejects 0 -> 2 and proves still_live.
    check = CORPUS["check"]
    lean = check.compiler()
    subprocess.run(["just", "projected-controls", check.library(lean).parent, lean, Path(DUMPS[1]).resolve()],
                   cwd=CLI.parent / "v11_rank", check=True)


if __name__ == "__main__":
    main()
