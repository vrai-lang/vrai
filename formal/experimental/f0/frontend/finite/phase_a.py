"""Exercise only the two refusal groups, separate from the canonical ledger."""
import csv
from collections import Counter
import run


def main():
    rows = run.table("../census/unified/unified.tsv")
    jobs = [(i, r) for i, r in enumerate(rows)
            if r["finite_detail"].startswith(("match admission", "bounded table key"))]
    if len(rows) != 294 or len(jobs) != 15 or any(r["stage"] != "loaded" for _, r in jobs):
        raise ValueError("Wave 3 target drift")
    graphs = run.export()
    counts = Counter()
    with (run.OUT / "phase-a.tsv").open("x") as f:
        writer = csv.DictWriter(f, fieldnames=run.FIELDS, restval="-", delimiter="\t", lineterminator="\n")
        writer.writeheader()
        for i, row in jobs:
            row["excluded"] = row["exclusions"]
            result = run.attempt(i, row, graphs[row["entry"]], "Expanded")
            for module in ("Start", "StartAudit"):
                error = run.check(run.OUT / f"case{i:02}", module, row["model"])
                if error:
                    raise ValueError(("initial step regression", i, module, error))
            writer.writerow(result)
            f.flush()
            counts[result["outcome"]] += 1
            print(i, row["model"], result["outcome"], result["detail"], flush=True)
    print(counts)
    if counts["failed"]:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
