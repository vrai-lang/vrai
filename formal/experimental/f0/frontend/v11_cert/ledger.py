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
            first = found.get(key(row))
            if first is None or first["outcome"] not in DONE:
                found[key(row)] = row
            elif row["outcome"] in DONE and any(row[c] != first[c] for c in ("outcome", "scope", "states", "failure")):
                raise SystemExit(f"two results for {key(row)}")
    source = {key(r): r for r in table(HERE.parent / "v11/v11_coverage.tsv")}
    fields = list(next(iter(found.values())))
    rows = []
    for r in table(HERE / "models.tsv"):
        if r["method"] != "-":
            if found.get(key(r), {}).get("outcome") not in DONE:
                raise SystemExit(f"no result for {key(r)}")
            rows.append(found[key(r)])
        else:  # listed so that nobody takes its absence for an oversight
            old = source[key(r)]
            rows.append({**dict.fromkeys(fields, "-"), "entry": r["entry"], "model": r["model"], "outcome": "deferred",
                         **{c: old[c] for c in ("scope", "exclusions", "constraints")},
                         "states": r["note"].split()[0], "detail": r["note"].split(", ", 1)[1]})
    with LEDGER.open("w") as f:
        writer = csv.DictWriter(f, fields, delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def count() -> None:
    old = {key(r): r for r in table(HERE.parent / "v11/v11_coverage.tsv")}
    merged = {k: (r["outcome"], r["scope"]) for k, r in old.items()}
    gained: list[tuple[str, bool]] = []
    for row in table(LEDGER):
        k, before = key(row), merged[key(row)]
        if any(row[c] != old[k][c] for c in ("exclusions", "scope", "constraints")):
            raise SystemExit(f"scope differs: {k}")
        if row["outcome"] not in DONE:
            continue
        if row["audit_roots"] != "1" or (before[0] in DONE and before[0] != row["outcome"]):
            raise SystemExit(f"unaudited or contradictory: {k}")
        if before[0] not in DONE:
            gained.append((row["scope"], row["constraints"] != "-"))
        merged[k] = (row["outcome"], row["scope"])
    for kind, n in sorted(Counter(merged.values()).items()):
        print(*kind, n)
    done = [v for v in merged.values() if v[0] in DONE]
    print(f"{len(done)} of {len(merged)} outcomes, {sum(s == 'full' for _, s in done)} full")
    print(f"{len(gained)} new here: {sum(s == 'full' for s, _ in gained)} full, "
          f"{sum(c for _, c in gained)} under constraints")


if __name__ == "__main__":
    if sys.argv[1] == "write":
        write([Path(x) for x in sys.argv[2:]])
    count()
