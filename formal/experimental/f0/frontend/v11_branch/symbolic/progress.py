"""Replay a source-derived progress check against the existing branching claims."""
from __future__ import annotations

import json
import sys
from pathlib import Path

from run import HERE, Lane, lane

MODULES = (HERE.parent / "V11Branch.lean", HERE / "BranchRegion.lean", HERE / "RegionCheck.lean")


def prove(runner: Lane, directory: Path, entry: str, model: str) -> str:
    proposal = runner.probe(directory, entry, model, HERE / "RegionProbe.lean")
    if isinstance(proposal, str):
        return proposal
    position, index, verdict = proposal
    name = json.dumps(model, ensure_ascii=False)
    place = f"⟨{position}, {index}⟩"
    if verdict == "true":
        statement = f"∃ scope, SafeW graph {name} scope [] [] [{place}]"
    else:
        statement = f"∃ scope v, ViolationW graph {name} scope {place} (.start v)"
    runner.compile(directory, "Result", f"""import RegionCheck
import CanonicalQuote
open F0.V11 BranchRegion
set_option Elab.async false
set_option maxRecDepth 65536
def graph : Surface.Graph := inputGraph% "source.json"
theorem accepted : decideSource graph {name} = some ({place}, {verdict}) := kernel_rfl%
theorem result : {statement} := certified accepted
""")
    runner.audit(directory, "readW", "BranchRegion.certified", "BranchRegion.decideSource", "Program.stays")
    return verdict


if __name__ == "__main__":
    driver = lane(MODULES)
    source, selection = sys.argv[5:]
    print(source, selection, prove(driver, driver.out / "proof", source, selection))
