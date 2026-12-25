"""What a row about a start-free load may say, and the ledger of such rows.

    python3 -B rows.py write RUN    make v11_load_coverage.tsv from RUN/results.tsv
    python3 -B rows.py check RUN    fail unless RUN proved the rows of v11_load_coverage.tsv

`../ledger/merge.py` calls `accepted` on every row before it uses one.
"""
import csv
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
LEDGER = HERE / "v11_load_coverage.tsv"
OUTCOME = "starts-not-evaluated"
# What a row says, and then what its run cost.
SAYS = "entry model outcome scope exclusions constraints starts source_sha256 graph_sha256 audit_roots".split()
FIELDS = [*SAYS, "cpu_s", "peak_mb"]
Row = dict[str, str]


def table(path: Path) -> list[Row]:
    with path.open() as f:
        return list(csv.DictReader(f, delimiter="\t"))


def pins() -> dict[str, Row]:
    """The corpus sources and their graphs, as every lane pins them."""
    return {r["entry"]: r for r in table(FRONTEND.parent / "census/files.tsv")}


def accepted(row: Row, admit: Row, pin: Row) -> None:
    """Stop unless the row says what its theorem does, about the model of the `v11` row `admit`. The theorem is made
    from these columns, so `prove.py` refuses what is false in them. This refuses what no theorem of the lane says."""
    def stop(why: str) -> None:
        raise SystemExit(f"start-free row, {why}: {row.get('entry')} {row.get('model')}")

    if set(row) != set(FIELDS):
        stop(f"unexpected columns {sorted(map(str, set(row) ^ set(FIELDS)))}")
    if row["outcome"] != OUTCOME:
        stop(f"cannot say {row['outcome']}")
    if row["starts"] != "-":
        stop("has a count of starts")
    if row["audit_roots"] != "1":
        stop("no audited root")
    if admit["outcome"] != "resource":
        # A count of starts or a verdict says more, and a refusal the opposite.
        stop(f"v11 says {admit['outcome']}")
    if (row["scope"] == "full") != (row["exclusions"] == "-") or any(
            row[c] != admit[c] for c in ("entry", "model", "scope", "exclusions", "constraints")):
        stop("another model or scope than in v11")
    if any(row[c] != pin[c] for c in ("source_sha256", "graph_sha256")):
        stop("about another source")


def checked(rows: list[Row]) -> list[Row]:
    admit, sources = {(r["entry"], r["model"]): r for r in table(FRONTEND / "v11/v11_coverage.tsv")}, pins()
    if len({(r["entry"], r["model"]) for r in rows}) != len(rows):
        raise SystemExit("duplicate identity")
    for row in rows:
        accepted(row, admit[row["entry"], row["model"]], sources[row["entry"]])
    return rows


def main(mode: str, run: Path) -> None:
    rows = checked(table(run / "results.tsv"))
    if mode == "write":
        with LEDGER.open("w") as f:
            writer = csv.DictWriter(f, FIELDS, delimiter="\t", lineterminator="\n")
            writer.writeheader()
            writer.writerows(rows)
    elif [[r[c] for c in SAYS] for r in rows] != [[r[c] for c in SAYS] for r in checked(table(LEDGER))]:
        raise SystemExit("the run did not prove the rows of the ledger")
    print(len(rows), "rows", OUTCOME)


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("write", "check"):
        raise SystemExit(__doc__)
    main(sys.argv[1], Path(sys.argv[2]))
