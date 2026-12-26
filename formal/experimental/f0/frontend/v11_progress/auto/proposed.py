"""The rank search with invariants from the automatic proposer of ../../v11_sym/auto, where the declared ones are not enough.

    python3 -B proposed.py BUILD OUT LEAN DUMP WRITER [PATH.spock::MODEL ...]

First the controls run, and one that fails ends it. Then the requests (by default REQUESTS) are measured, and
OUT/results.tsv says how each ended. An open request is no error.

REQUESTS are the ten that stop at safety with their declared invariants. The proposer or its author had seen most of their files before
it was measured, and the failures of all ten have been read. So whatever is won here is development evidence and no clean result.
"""
import copy
import csv
import json
import runpy
import sys
import tempfile
from dataclasses import replace
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
controls = runpy.run_path(str(HERE / "controls.py"))
auto, need, disproved = controls["auto"], controls["need"], controls["fixed"]["disproved"]
from proposer import Answer, Proposer  # noqa: E402  propose.py says where it is
from syntax import inside  # noqa: E402

CONTROL = f"{controls['PLACE']}/short.spock"
REQUESTS = (*(f"spock/specs/coffee_can.spock::{m}" for m in ("hundred_beans", "thousand_beans", "three_thousand_beans")),
            *(f"spock/specs/ddmin.spock::{m}" for m in ("ddmin_monotone", "ddmin_stateful", "ddmin_dual_minimal", "ddmin_tight_budget")),
            "spock/specs/binary_search.spock::five_values", "spock/specs/span_tree.spock::five_nodes",
            "spock/specs/span_tree_test.spock::four_nodes")


class Replayed:
    """In the place of the proposer: an answer that was made before."""

    def __init__(self, answer: Answer) -> None:
        self.answer = answer

    def ask(self, graph: bytes, model: str, out: Path) -> Answer:
        return self.answer


def attempt(paths: dict[str, Path], model: str, name: str, proposer: Any) -> tuple[Any, dict[str, object]]:
    request = auto["Request"](auto["graph_of"](CONTROL, paths["dump"]), model)
    run = auto["Auto"](request, name, paths, proposer=proposer)
    return run, run.run_it()


def tighter(answer: Answer) -> Answer:
    """The same proposal with the bound 1 in the place of 4. Then the starts are not in the invariant."""
    proposal = copy.deepcopy(answer.proposal)
    graph = proposal["hint_graph"]
    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    added = [i for i in entry["ast"]["items"] if "Impl" in i][-1]
    bounds = [e for e in inside(added) if e.get("kind") == {"Int": 4}]
    need(bool(bounds), "short::holds: the proposal has no bound 4")
    for e in bounds:
        e["kind"] = {"Int": 1}
    return replace(answer, proposal=proposal)


def control(paths: dict[str, Path], proposer: Any) -> list[str]:
    run, record = attempt(paths, "holds", "short_alone", None)
    need(record["outcome"] == "open" and record["blame"] == "safety", f"short::holds without the proposer: {record}")
    run, record = attempt(paths, "holds", "short", proposer)
    need(record["outcome"] == "won" and record["invariant"] == "guessed", f"short::holds: {record}")
    audit = (run.dir / "SettledAudit.log").read_text().strip()
    answer = proposer.ask(run.request.graph, "holds", paths["out"] / "answer")
    said = [f"won\tshort::holds after {record['guesses']} guesses, {record['origins']}\n{audit}"]
    run, record = attempt(paths, "unfair", "short", proposer)
    need(record["outcome"] == "open" and record["blame"] == "enabledness", f"short::unfair: {record}")
    said.append(f"no proof\tshort::unfair, {record['blame']}; {disproved(run, 'short::unfair')}")
    run, record = attempt(paths, "holds", "short_tighter", Replayed(tighter(answer)))
    need(record["outcome"] == "open" and record["blame"] == "safety", f"short::holds with a wrong invariant: {record}")
    return [*said, f"no proof\tshort::holds with an invariant that a start breaks: {record['detail'][:100]}"]


def main() -> None:
    check = auto["check"]
    paths = {k: Path(x).resolve() for k, x in zip(check["NAMES"], sys.argv[1:6], strict=True)}
    requests = sys.argv[6:] or REQUESTS
    check["library"](paths, [*check["GOALS"], "V11TemporalSearch"])
    with tempfile.TemporaryDirectory() as place, (paths["out"] / "results.tsv").open("w") as f:
        proposer = Proposer.make(paths, Path(place) / "native")
        print("\n".join(control(paths, proposer)), flush=True)
        table = csv.DictWriter(f, auto["MORE"], delimiter="\t", lineterminator="\n", restval="-")
        table.writeheader()
        won = 0
        for asked in requests:
            record = auto["measured"](asked, paths, proposer)
            won += record["outcome"] == "won"
            table.writerow(record)
            f.flush()
            print("\t".join(f"{k}={v}" for k, v in record.items()), flush=True)
    print(f"{won} of {len(requests)} won, policy {auto['DIGEST'][:16]}. Development evidence")


if __name__ == "__main__":
    main()
