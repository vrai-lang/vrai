"""Check an occurrence-by-occurrence result when a branching choice is impossible."""
from __future__ import annotations

import json
import re
import sys
from pathlib import Path

from choices import LIBRARY
from run import HERE, Lane, lane

MODULES = (*LIBRARY, HERE / "Exclusion.lean", HERE / "ExclusionCheck.lean")


def prove(runner: Lane, directory: Path, entry: str, model: str) -> tuple[bool, ...]:
    proposal = runner.propose(directory, entry, model, HERE / "ExclusionProbe.lean")
    if proposal == "open":
        return ()
    rows = []
    for line in proposal.splitlines():
        match = re.fullmatch(r"([0-9]+) ([0-9]+) (true|false)", line)
        if not match:
            raise SystemExit(f"unexpected proposal {proposal!r}")
        rows.append(match.groups())
    places = [f"(⟨{p}, {i}⟩, {b})" for p, i, b in rows]
    name = json.dumps(model, ensure_ascii=False)
    runner.compile(directory, "Result", f"""import ExclusionCheck
import CanonicalQuote
open F0.V11 Exclusion
set_option Elab.async false
set_option maxRecDepth 65536
def graph : Surface.Graph := inputGraph% "source.json"
def places : List (Occurrence × Bool) := [{", ".join(places)}]
theorem accepted : results graph {name} = some places := kernel_rfl%
theorem result : ∀ k b, (k, b) ∈ places → if b then ∃ scope, SafeW graph {name} scope [] [] [k]
    else ∃ scope v, ViolationW graph {name} scope k (.start v) := certified accepted
""")
    runner.audit(directory, "readW", "Exclusion.certified", "Exclusion.results", "Exclusion.excludes")
    return tuple(b == "true" for _, _, b in rows)


if __name__ == "__main__":
    driver = lane(MODULES)
    source, selection = sys.argv[5:]
    print(source, selection, prove(driver, driver.out / "proof", source, selection) or "open")
