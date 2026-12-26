"""Prove every requested branching property in one model or leave the batch open."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from progress import MODULES
from run import HERE, Lane, lane

LIBRARY = (*MODULES, HERE / "LocalChoices.lean", HERE / "ChoiceCheck.lean")


def batch(runner: Lane, directory: Path, entry: str, model: str, *,
          module: str, namespace: str, coverage: str, witnesses: str) -> int:
    proposal = runner.propose(directory, entry, model, HERE / f"{module}Probe.lean")
    if proposal == "open":
        return 0
    if not re.fullmatch(r"[0-9]+ [0-9]+(?:\n[0-9]+ [0-9]+)*", proposal):
        raise SystemExit(f"unexpected proposal {proposal!r}")
    places = [f"⟨{p}, {i}⟩" for p, i in (line.split() for line in proposal.splitlines())]
    name = json.dumps(model, ensure_ascii=False)
    runner.compile(directory, "Result", f"""import {module}Check
import CanonicalQuote
open F0.V11
set_option Elab.async false
set_option maxRecDepth 65536
def graph : Surface.Graph := inputGraph% "source.json"
def places : List Occurrence := [{", ".join(places)}]
theorem accepted : {namespace}.checkSource graph {name} = some places := kernel_rfl%
theorem result : ∃ scope, SafeW graph {name} scope [] [] places := {namespace}.certified accepted
""")
    runner.audit(directory, "readW", f"{namespace}.certified", f"{namespace}.checkSource",
                 witnesses, coverage=coverage)
    return len(places)


def prove(runner: Lane, directory: Path, entry: str, model: str) -> int:
    return batch(runner, directory, entry, model, module="Choice", namespace="LocalChoices",
                 coverage="BranchInduct.covers", witnesses="LocalChoices.supports_sound")


if __name__ == "__main__":
    driver = lane(LIBRARY)
    source, selection = sys.argv[5:]
    count = prove(driver, driver.out / "proof", source, selection)
    print(source, selection, f"{count} proved" if count else "open")
