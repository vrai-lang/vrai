"""Join run results into the lane's ledger.

    python3 -B ledger.py RUN [RUN ...]    write v11_cert_coverage.tsv from results.tsv files

A model marked `kept` has more states than prove.py replays now. Its row stays as it is.
`../ledger` joins this ledger with those of v11/ and cli/, and counts.
"""
import csv
import sys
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
    earlier = {key(r): r for r in table(LEDGER)}
    fields = list(next(iter(found.values())))
    rows = []
    for r in table(HERE / "models.tsv"):
        if r["method"] == "kept":
            if earlier[key(r)]["outcome"] not in DONE or key(r) in found:
                raise SystemExit(f"not an earlier proof: {key(r)}")
            rows.append(earlier[key(r)])
        elif r["method"] != "-":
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


if __name__ == "__main__":
    write([Path(x) for x in sys.argv[1:]])
