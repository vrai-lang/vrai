"""Replay invariants that are already known, one after the other on one machine, and say where the time goes.

    python3 -B bench.py BUILD OUT LEAN DUMP WRITER [CASE ...]

**Assisted benchmark.** A person or the search of ../synthesis supplied every invariant of bench.tsv, so no result here is
automatic coverage, and nothing here writes to a ledger or a receipt. It is for a change to the checker or the writer: run it
before and after, and compare the figures of the same machine only.

The proof, the claim and the audit are those of ../prove.py, one process at a time. An empty `hint` is that of the target's own
row, and `options` replace those of the row. A case fails without a proof, and also if its claim is not the one of the first case
of the same target, word for word.
"""
import csv
import json
import os
import runpy
import sys
from pathlib import Path
from typing import Any

os.environ["JOBS"], os.environ["RECEIPTS"] = "1", "off"  # before prove.py reads them
HERE = Path(__file__).resolve().parent
replay = runpy.run_path(str(HERE / "replay.py"))
prove, landings = replay["prove"], replay["profile"]["landings"]
MEASURED = ("outcome", "scope", "predicates", "parts", "cpu_s", "peak_mb", "cert_kb", "detail")
KINDS = ("step", "own", "start")  # the modules that check pieces. The rest is `other`
FIELDS = ("case", "target", "outcome", "scope", "predicates", "parts", "leaves", "cpu_s", "step_s", "own_s", "start_s", "other_s",
          "peak_mb", "cert_kb", "claim", "detail")


def claim(directory: Path) -> str:
    """The statement that the audit compared with the result."""
    lines = (directory / "ProofAudit.lean").read_text().splitlines()
    return next(x for x in lines if x.startswith("example : ") and "result" in x)


def measured(case: dict[str, str], rows: dict[str, dict[str, str]], paths: dict[str, Path]) -> dict[str, Any]:
    out = paths["out"] / case["case"]
    out.mkdir()
    row = dict(rows[case["target"]])
    if case["hint"] != "-":
        row["hint"] = case["hint"]
    if case["options"] != "-":
        row["options"] = replay["with_options"](row["options"], case["options"].split())
    model = prove["Model"](row, {**paths, "out": out})
    record = model.attempt()
    took = dict.fromkeys((*KINDS, "other"), 0.0)
    for name, (seconds, _) in model.costs.items():
        kind = name.rstrip("0123456789").lower()
        took[kind if kind in KINDS else "other"] += seconds
    found = dict(case=case["case"], target=case["target"], **{k: record[k] for k in MEASURED},
                 **{f"{k}_s": f"{v:.1f}" for k, v in took.items()})
    if (model.dir / "cert.json").exists():
        found["leaves"] = sum(1 for _ in landings(json.loads((model.dir / "cert.json").read_text())["step"]))
    if record["outcome"] == "safe":
        found["claim"] = claim(model.dir)
    for olean in model.dir.glob("*.olean"):
        olean.unlink()
    print(*(f"{k}={found.get(k, '-')}" for k in FIELDS if k != "claim"), flush=True)
    return found


def main() -> None:
    paths = dict(zip(("build", "out", "lean", "dump", "writer"), (Path(x).resolve() for x in sys.argv[1:6]), strict=True))
    table = prove["v11"]["table"]
    rows = {prove["named"](r): r for r in table(HERE.parent / "targets.tsv") + table(HERE.parent / "open.tsv")}
    cases, wanted = table(HERE / "bench.tsv"), set(sys.argv[6:])
    if missing := wanted - {c["case"] for c in cases}:
        raise SystemExit(f"not in bench.tsv: {', '.join(sorted(missing))}")
    paths["out"].mkdir(parents=True)
    claims: dict[str, str] = {}
    failed = []
    with (paths["out"] / "bench.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n", restval="-")
        writer.writeheader()
        for case in cases:
            if wanted and case["case"] not in wanted:
                continue
            found = measured(case, rows, paths)
            writer.writerow(found)
            f.flush()
            if found["outcome"] != "safe":
                failed.append(f"{case['case']}: no proof")
            elif found["claim"] != claims.setdefault(case["target"], found["claim"]):
                failed.append(f"{case['case']}: another claim")
    if failed:
        raise SystemExit("\n".join(failed))


if __name__ == "__main__":
    main()
