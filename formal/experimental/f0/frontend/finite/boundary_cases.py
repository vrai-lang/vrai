"""Isolated expression evidence. No result here is a canonical verdict."""
import json

import run
from limits import compile_job

# Pinned census positions and independently expected constant names/sizes.
CONSTANTS = {
    84: ("PROCS", 4), 85: ("PROCS", 10), 86: ("PROCS", 4),
    138: ("spock/specs/sync_termination_detection.spock#NODES", 3),
    139: ("spock/specs/sync_termination_detection.spock#NODES", 4),
    208: ("PROCS", 2), 209: ("PROCS", 3),
    **{i: ("NODES", 4) for i in range(266, 270)}, 272: ("NODES", 7),
}


def main() -> None:
    graphs = run.export()
    rows = run.table("../census/unified/unified.tsv")
    cases = {i: f'constant g{i} {json.dumps(rows[i]["model"])} {json.dumps(k)} {n}'
             for i, (k, n) in CONSTANTS.items()}
    for fn, indices in [("allocation", [77, 250, 251, 255]), ("voucher", range(285, 289))]:
        for i in indices:
            cases[i] = f'{fn} g{i} {json.dumps(rows[i]["model"])}'

    def batch(name, module, expected, jobs):
        d = run.OUT / name
        d.mkdir()
        body = [f"import {module}", f"open Frontend.{module}", "set_option Elab.async false",
                "set_option maxRecDepth 65536", "set_option maxHeartbeats 24000000"]
        checks = ["import Cases", "import BoundAudit"]
        if name == "sets0":
            checks.append("run_cmd auditBound ``Frontend.SetCases.controls []")
        for i, call in jobs:
            (d / f"{i}.json").write_bytes(graphs[rows[i]["entry"]])
            body.append(f'def g{i} : Surface.Graph := inputGraph% "{i}.json"')
            body.append(f"theorem case{i} : {call} = true := by decide +kernel")
            checks.append(f"run_cmd auditBound ``case{i} [``{expected}]")
        for unit, lines in [("Cases", body), ("Audit", checks)]:
            (d / f"{unit}.lean").write_text("\n".join(lines) + "\n")
            compile_job(d, unit)
        print(d, flush=True)

    for start in range(0, len(cases), 4):
        batch(f"sets{start}", "SetCases", "F0.Loading.FiniteSets.carrier",
              list(cases.items())[start:start+4])
    batch("patterns", "PatternCases", "F0.Loading.prepare",
          [(83, "barrier g83"), (200, "stutter g200"),
           (121, 'mutex g121 "three"'), (122, 'mutex g122 "four"')])
    batch("receivers", "ReceiverCases", "Frontend.ReceiverCases.observe",
          [(180, "queue g180"), (257, "register g257")])


if __name__ == "__main__":
    main()
