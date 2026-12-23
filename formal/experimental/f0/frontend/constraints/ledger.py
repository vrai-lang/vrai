"""Fail unless a run gives exactly the rows of constraints.tsv, times aside."""
import csv
import sys
from pathlib import Path


def rows(path):
    with Path(path).open() as f:
        return [{k: v for k, v in r.items() if k != "seconds"} for r in csv.DictReader(f, delimiter="\t")]


expected, actual = rows(Path(__file__).with_name("constraints.tsv")), rows(sys.argv[1])
for r in expected:
    if r not in actual:
        print("missing or changed", r["entry"], r["model"])
for r in actual:
    if r not in expected:
        print("not in the ledger", r["entry"], r["model"])
print(len(actual), "rows")
sys.exit(expected != actual)
