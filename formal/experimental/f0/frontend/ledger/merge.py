"""Join the three Wave 9 ledgers into one row for each of the 294 identities.

    python3 -B merge.py write    write coverage.tsv and print its counts
    python3 -B merge.py check    fail unless coverage.tsv is what `write` would produce

Nothing is proved here. The rows repeat what each lane's kernel runs established, and name the
lane. Any contradiction between the lanes stops the merge.
"""
import csv
import io
import re
import sys
from collections import Counter
from pathlib import Path

HERE = Path(__file__).resolve().parent
FRONTEND = HERE.parent
LEDGER = HERE / "coverage.tsv"
CAP = 2000  # states of a closure that may still be replayed
DONE = {"safe", "violation"}
CONCLUDED = {"safe": {"verified-full", "verified-full-constrained", "verified-projected"}, "violation": {"refuted"}}
FIELDS = ("entry model outcome scope exclusions constraints states failure proved_by over_cap v10_agreement "
          "cli detail").split()
Key = tuple[str, str]
Row = dict[str, str]


def table(path: str) -> dict[Key, Row]:
    with (FRONTEND / path).open() as f:
        rows = list(csv.DictReader(f, delimiter="\t"))
    found = {(r["entry"], r["model"]): r for r in rows}
    if len(found) != len(rows):
        raise SystemExit(f"duplicate identity in {path}")
    return found


def size(admit: Row, cert: Row, bound: Row) -> str:
    """The number of states, `>n` if only that many were counted, or `-` if nobody counted."""
    for row in (admit, cert):
        if row.get("states", "-") != "-":
            return row["states"]
    past = re.fullmatch(r"large (\d+)", admit["detail"])
    return f">{int(past[1]) - 1}" if past else bound.get("states", "-")


def merge(key: Key, admit: Row, cert: Row, cli: Row, bound: Row) -> Row:
    proofs = {lane: row for lane, row in (("W9-1", admit), ("W9-2", cert)) if row.get("outcome") in DONE}
    for column in ("scope", "exclusions", "constraints"):
        if cert and cert[column] != admit[column]:
            raise SystemExit(f"{column} differs: {key}")
    for column in ("outcome", "states", "failure"):
        if len({row[column] for row in proofs.values()}) > 1:
            raise SystemExit(f"two proofs differ in {column}: {key}")
    if any(int(row["audit_roots"]) < 1 for row in proofs.values()):
        raise SystemExit(f"no audited root: {key}")
    first = next(iter(proofs.values()), admit)
    outcome, states = first["outcome"], size(first, cert, bound)
    if cli["status"] not in ("unverified", "not-run") and cli["status"] not in CONCLUDED.get(outcome, ()):
        raise SystemExit(f"the CLI says {cli['status']}: {key}")
    # A trace is no closure, and a model that is refused has no states to replay.
    large = states != "-" and int(states.lstrip(">")) + states.startswith(">") > CAP
    over = "-" if not large or outcome in ("violation", "refused") else "kept" if proofs else "deferred"
    said = cert["detail"] if not proofs and cert else admit["detail"]
    return dict(entry=key[0], model=key[1], outcome=outcome, scope=first["scope"], exclusions=first["exclusions"],
                constraints=first["constraints"], states=states, failure=first["failure"],
                proved_by="+".join(proofs) or "-", over_cap=over, v10_agreement=admit["agreement"],
                cli=cli["status"], detail="-" if proofs else said)


def merged() -> list[Row]:
    admit, cert = table("v11/v11_coverage.tsv"), table("v11_cert/v11_cert_coverage.tsv")
    cli, bounds = table("cli/corpus.tsv"), table("ledger/bounds.tsv")
    if len(admit) != 294 or admit.keys() != cli.keys() or not cert.keys() | bounds.keys() <= admit.keys():
        raise SystemExit("not the 294 identities of the census")
    return [merge(k, row, cert.get(k, {}), cli[k], bounds.get(k, {})) for k, row in admit.items()]


def report(rows: list[Row]) -> None:
    for outcome, scope in sorted({(r["outcome"], r["scope"]) for r in rows}):
        print(outcome, scope, sum((r["outcome"], r["scope"]) == (outcome, scope) for r in rows))
    done = [r for r in rows if r["outcome"] in DONE]
    concluded = [r for r in rows if r["cli"] not in ("unverified", "not-run")]
    print("L9", len(done), "of", len(rows), dict(Counter(r["proved_by"] for r in done)))
    print("F9", sum(r["scope"] == "full" for r in done))
    print("C9", len(concluded), dict(Counter(r["cli"] for r in rows)))
    print("R9", sum(r["outcome"] == "refused" for r in rows))
    print("over the cap", dict(Counter(r["over_cap"] for r in rows if r["over_cap"] != "-")),
          "and the CLI concluded", sum(r["over_cap"] == "kept" for r in concluded), "of those kept")
    print("v1.0.1 agreements", sum(r["v10_agreement"] == "proved" for r in rows), "of",
          sum(r["v10_agreement"] != "-" for r in rows))


def main(mode: str) -> None:
    rows, text = merged(), io.StringIO()
    writer = csv.DictWriter(text, FIELDS, delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
    if mode == "write":
        LEDGER.write_text(text.getvalue())
    elif LEDGER.read_text() != text.getvalue():
        raise SystemExit("coverage.tsv is stale")
    report(rows)


if __name__ == "__main__":
    if sys.argv[1:] not in (["write"], ["check"]):
        raise SystemExit(__doc__)
    main(sys.argv[1])
