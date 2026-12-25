"""Replay one row of ../targets.tsv or ../open.tsv from nothing, with other options for the certificate writer.

    python3 -B replay.py BUILD OUT LEAN DUMP WRITER FILE::MODEL [option=number ...]

The proof, the claim and the audit are those of prove.py. An option here replaces the one of the same name in the row,
and the writer reads nothing else, so only the certificate changes. No receipt is read or written. SAMPLE=n is that of
prove.py: it checks n modules of each run, projects the time and proves nothing.
"""
import csv
import runpy
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
prove = runpy.run_path(str(HERE.parent / "prove.py"))
profile = runpy.run_path(str(HERE / "profile.py"))


def with_options(options: str, changed: list[str]) -> str:
    """The options of a row, each replaced by the one of CHANGED with the same name."""
    found = dict(x.split("=", 1) for x in ([] if options == "-" else options.split()))
    found.update(x.split("=", 1) for x in changed)
    return " ".join(f"{k}={v}" for k, v in found.items()) or "-"


def main() -> None:
    paths = dict(zip(("build", "out", "lean", "dump", "writer"), (Path(x).resolve() for x in sys.argv[1:6]), strict=True))
    name, changed = sys.argv[6], sys.argv[7:]
    table = prove["v11"]["table"]
    rows = table(HERE.parent / "targets.tsv") + table(HERE.parent / "open.tsv")
    row = next((r for r in rows if prove["named"](r) == name), None)
    if row is None:
        raise SystemExit("not in targets.tsv or open.tsv")
    if changed:
        row = dict(row, options=with_options(row["options"], changed))
    paths["out"].mkdir(parents=True)
    model = prove["Model"](row, paths)
    record = model.attempt()
    with (paths["out"] / "results.tsv").open("w") as f:
        writer = csv.DictWriter(f, prove["FIELDS"], delimiter="\t", lineterminator="\n")
        writer.writeheader()
        writer.writerow(record)
    print(f"options {row['options']}")
    print(*(f"{k}={v}" for k, v in record.items()))
    profile["report"](model.dir)
    raise SystemExit(record["outcome"] not in ("safe", "sampled"))


if __name__ == "__main__":
    main()
