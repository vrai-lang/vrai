"""Join run results into the lane's ledger, and count v1.1 outcomes over both ledgers.

    python3 -B ledger.py write RUN [RUN ...]    write v11_cert_coverage.tsv from results.tsv files
    python3 -B ledger.py count                  count outcomes of v11/ and v11_cert/ together
"""
import csv
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
LEDGER = HERE / "v11_cert_coverage.tsv"
DONE = {"safe", "violation"}


def table(path: Path) -> list[dict[str, str]]:
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def key(row: dict[str, str]) -> tuple[str, str]:
    return row["entry"], row["model"]


def write(runs: list[Path]) -> None:
    found: dict[tuple[str, str], dict[str, str]] = {}
    for run in runs:
        for row in table(run / "results.tsv"):
            # A later run may finish what an earlier one did not, and nothing else.
            if key(row) in found and found[key(row)]["outcome"] in DONE:
                raise SystemExit(f"two results for {key(row)}")
            found[key(row)] = row
    models = [r for r in table(HERE / "models.tsv") if r["method"] != "-"]
    if {key(r) for r in models} != set(found):
        raise SystemExit(f"runs and models.tsv differ: {({key(r) for r in models}) ^ set(found)}")
    with LEDGER.open("w") as f:
        writer = csv.DictWriter(f, list(next(iter(found.values()))), delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(found[key(r)] for r in models)


def count() -> None:
    old = {key(r): r for r in table(HERE.parent / "v11/v11_coverage.tsv")}
    merged = {k: (r["outcome"], r["scope"]) for k, r in old.items()}
    gained = 0
    for row in table(LEDGER):
        k, before = key(row), merged[key(row)]
        if row["exclusions"] != old[k]["exclusions"] or row["scope"] != old[k]["scope"]:
            raise SystemExit(f"scope differs: {k}")
        if row["outcome"] not in DONE:
            continue
        if row["audit_roots"] != "1" or (before[0] in DONE and before[0] != row["outcome"]):
            raise SystemExit(f"unaudited or contradictory: {k}")
        gained += before[0] not in DONE
        merged[k] = (row["outcome"], row["scope"])
    for kind, n in sorted(Counter(merged.values()).items()):
        print(*kind, n)
    done = [v for v in merged.values() if v[0] in DONE]
    print(f"{len(done)} of {len(merged)} outcomes, {sum(s == 'full' for _, s in done)} full; "
          f"{gained} new here")


if __name__ == "__main__":
    if sys.argv[1] == "write":
        write([Path(x) for x in sys.argv[2:]])
    count()
