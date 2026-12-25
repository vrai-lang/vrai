"""Replay known invariants one after the other on one machine, whole and pruned, and say where the time goes.

    python3 -B bench.py BUILD OUT LEAN DUMP WRITER [CASE ...]

**Assisted benchmark.** Every row of bench.tsv has an invariant that a person or the search of ../synthesis supplied, so no result here
is automatic coverage, and nothing here writes to the ledger or a receipt.

The claim, the proof and the audit are those of ../prove.py, one process at a time and without receipts. An empty `hint` column is
the hint of the target's own row. With `prune`, prune.py first looks for predicates that no obligation needs, by reading the
certificate (`trace`) or by leaving out groups after that (`delete`). The proof of what is left has every obligation of the model:
the starts, the preservation of what is left, and every invariant. A case passes only if the claim is the one of the case
without pruning, word for word, and the audit accepts it.
"""
import csv
import json
import os
import runpy
import sys
from pathlib import Path
from typing import Any

HERE = Path(__file__).resolve().parent
os.environ["RECEIPTS"] = "off"
pruning = runpy.run_path(str(HERE / "prune.py"))
profile = runpy.run_path(str(HERE / "profile.py"))
prove = pruning["prove"]
prove["Model"].prove.__globals__["JOBS"] = 1
FIELDS = ("case target outcome scope predicates parts leaves reasons cases frame hypothesis cpu_s step_s own_s start_s other_s imports_s "
          "peak_mb cert_kb claim detail").split()


def empty(model: Any) -> float:
    """CPU seconds of a process that imports what a piece imports and proves nothing."""
    model.run("Empty", ["-DwarningAsError=true", "Empty.lean"], prove["MEMORY"])
    return model.costs["Empty"][0]


def claim(directory: Path) -> str:
    """The statement that the audit compared with the result."""
    lines = (directory / "ProofAudit.lean").read_text().splitlines()
    return next(x for x in lines if x.startswith("example : ") and "result" in x)


def replay(case: dict[str, str], paths: dict[str, Path]) -> dict[str, object]:
    out = paths["out"] / case["case"]
    out.mkdir()
    row = pruning["row_for"](case["target"], None if case["hint"] == "-" else case["hint"])
    options = [] if row["options"] == "-" else row["options"].split()
    options += [] if case["options"] == "-" else case["options"].split()
    if case["prune"] != "-":
        (out / "pruning").mkdir()
        found = pruning["prune"](pruning["Writer"](dict(row, options=" ".join(options) or "-"), {**paths, "out": out / "pruning"}))
        (out / "pruned.json").write_text(json.dumps(found, indent=1) + "\n")
        options.append(f"skip={found['traced_skip' if case['prune'] == 'trace' else 'skip']}")
    model = prove["Model"](dict(row, options=" ".join(options) or "-"), {**paths, "out": out, "receipts": None})
    record = dict(model.attempt())
    result: dict[str, object] = dict(case=case["case"], target=case["target"], claim="-", **{
        k: record[k] for k in ("outcome", "scope", "predicates", "parts", "cpu_s", "peak_mb", "cert_kb", "detail")})
    if (model.dir / "cert.json").exists():
        cert = json.loads((model.dir / "cert.json").read_text())
        kinds = pruning["kinds"](cert)
        result.update(leaves=sum(1 for land in profile["landings"](cert["step"])), reasons=sum(kinds.values()),
                      **{k: kinds.get(k, 0) for k in ("cases", "frame", "hypothesis")})
    took = {k: 0.0 for k in ("step_s", "own_s", "start_s", "other_s")}
    for name, (seconds, _) in model.costs.items():
        kind = name.rstrip("0123456789").lower() + "_s"
        took[kind if kind in took else "other_s"] += seconds
    result.update({k: f"{v:.1f}" for k, v in took.items()})
    if record["outcome"] == "safe":
        result["claim"] = claim(model.dir)
        pieces = sum(name.rstrip("0123456789") in ("Step", "Own", "Start", "Frame") for name in model.costs)
        (model.dir / "Empty.lean").write_text("import Data\n")
        result["imports_s"] = f"{pieces * empty(model):.1f}"
    for olean in model.dir.glob("*.olean"):
        olean.unlink()
    print(*(f"{k}={result.get(k, '-')}" for k in FIELDS if k != "claim"), flush=True)
    return result


def main() -> None:
    paths = dict(zip(("build", "out", "lean", "dump", "writer"), (Path(x).resolve() for x in sys.argv[1:6]), strict=True))
    with (HERE / "bench.tsv").open() as f:
        cases = list(csv.DictReader(f, delimiter="\t"))
    if wanted := set(sys.argv[6:]):
        if missing := wanted - {c["case"] for c in cases}:
            raise SystemExit(f"not in bench.tsv: {', '.join(sorted(missing))}")
        cases = [c for c in cases if c["case"] in wanted]
    paths["out"].mkdir(parents=True)
    claims: dict[str, str] = {}
    failed = False
    with (paths["out"] / "bench.tsv").open("w") as f:
        writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n", restval="-")
        writer.writeheader()
        for case in cases:
            result = replay(case, paths)
            writer.writerow(result)
            f.flush()
            same = result["claim"] == claims.setdefault(case["target"], str(result["claim"]))
            if result["outcome"] != "safe" or not same:
                failed = True
                print(f"{case['case']}: {'another claim' if result['outcome'] == 'safe' else 'no proof'}", flush=True)
    raise SystemExit(failed)


if __name__ == "__main__":
    main()
