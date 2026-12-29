"""Experimental projected rankings. A failed decrease is compatible with eventual success."""
import os
from pathlib import Path
import subprocess
import tempfile

from cases import BIN, CLI, DUMPS
from inventory import require
from run import collect, digest, invoke
from validate import CORPUS, observation

ENTRY = "ci/language_pairs/last/rank_controls.spock"


def projected(model: str, rank: str, outcome: str, log: Path) -> None:
    case = collect(ENTRY, model, log)
    code, stock = case["stock"]
    require(code == 0 and stock["outcome"] == {"kind": "ok"} and stock["unchecked"] == []
            and stock["trace"] == [], (model, stock))
    result = observation(case, ENTRY, model)
    selection = dict(model=model, fairness=3, properties=4, property_index=0, position=5, index=0,
                     property="finishes", eventuality="done", rank=rank, helper="advance")
    require(result.get("projected_rank") == dict(request=result["receipt"]["request"], selection=selection,
                                                statement=f"RankingStatementV11.Eventually.{outcome}"), result)
    scope = dict(omitted=[["fairness", 3], ["properties", 4], ["rankings", 5]], constraints=[], pending=[])
    require(result["scope"] == scope, result)
    print(model, result["projected_rank"], scope, flush=True)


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
        projected("decreasing", "distance", "Certified", log)
        projected("constant_rank", "flat", "Failed", log)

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
