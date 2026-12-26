"""Select a symbolic branching proof from the source, then check and audit it."""
from __future__ import annotations

from pathlib import Path
import sys

import boundary
import choices
import exclusion
import linked
import orders
import progress
from run import FAIR, HERE, Lane, lane

MODULES = (
    *dict.fromkeys((*FAIR, *exclusion.MODULES, *boundary.MODULES, *orders.MODULES)),
    HERE / "BranchImports.lean",
    HERE / "ImportProposal.lean",
)


def decide(runner: Lane, directory: Path, entry: str, model: str) -> str:
    directory.mkdir()
    selection = directory / "selection"
    proof = directory / "proof"
    route = runner.propose(selection, entry, model, HERE / "SelectProbe.lean")
    if route in ("open", "unsupported"):
        return route
    if route.startswith("linked "):
        if runner.propose(proof, entry, model, HERE / "SelectProbe.lean") != route:
            raise SystemExit("import proposal changed during proof")
        answer = linked.prove(runner, proof, model, route)
        route = route.splitlines()[0]
    elif route == "fair":
        answer = runner.prove(proof, entry, model)
    elif route == "progress":
        answer = progress.prove(runner, proof, entry, model)
    elif route == "exclusion":
        answers = exclusion.prove(runner, proof, entry, model)
        answer = " ".join("true" if b else "false" for b in answers)
    else:
        if route == "choices":
            check = choices.prove
        elif route == "boundary":
            check = boundary.prove
        elif route == "orders":
            check = orders.prove
        else:
            raise SystemExit(f"unexpected strategy {route!r}")
        count = check(runner, proof, entry, model)
        answer = " ".join(["true"] * count)

    # The driver and the independent replay each read the source. A concurrent
    # edit must not change what the selector saw between those two reads.
    if (selection / "source.json").read_bytes() != (proof / "source.json").read_bytes():
        raise SystemExit("source export changed during proof")
    if not answer or answer in ("open", "unsupported"):
        return "open"
    print(f"{model}: {route}, audited {proof / 'Result.lean'}", flush=True)
    return answer


if __name__ == "__main__":
    driver = lane(MODULES)
    source, selection = sys.argv[5:]
    print(source, selection, decide(driver, driver.out / "request", source, selection))
