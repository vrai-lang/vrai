"""Require every old load and check the next boundary for each constructor case."""
from collections import Counter
import csv
from pathlib import Path
import sys

work = Path(sys.argv[1])
baseline = Path(__file__).resolve().parents[1] / "census/integrated/integrated.tsv"
with baseline.open() as f:
    old = list(csv.DictReader(f, delimiter="\t"))
with (work / "Scan.log").open() as f:
    scan = [row[1:] for row in csv.reader(f, delimiter="\t") if row and row[0] == "ROW"]
loads = {"admitted", "loaded"}
moved = Counter()
for row, (entry, model, stage, reason, excluded) in zip(old, scan, strict=True):
    if (entry, model) != (row["entry"], row["model"]):
        raise ValueError(f"identity changed at {entry}::{model}")
    if row["stage"] in loads and (stage, reason, excluded) != (row["stage"], row["reason"], row["excluded"]):
        raise ValueError(f"load changed at {entry}::{model}")
    if reason.startswith("modules: unresolved"):
        raise ValueError(f"{entry}::{model} {reason}")
    if row["reason"].startswith("modules: unresolved name "):
        if reason.startswith("modules:"):
            raise ValueError(f"module refusal at {entry}::{model}")
        moved[reason] += 1
if len(scan) != 294 or moved.total() != 16:
    raise ValueError("unexpected census")
with (work / "integrated.tsv").open("w") as f:
    writer = csv.writer(f, delimiter="\t", lineterminator="\n")
    writer.writerow(["entry", "model", "stage", "reason", "excluded"])
    writer.writerows(scan)
print("Integrated", Counter(row[2] for row in scan))
print("Constructor cases", moved)
