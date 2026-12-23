"""Combine induction outcomes with the separately checked ledger trace."""
import csv
import re
import sys
from collections import Counter
from pathlib import Path

out = Path(sys.argv[1])
audit = (out / "Audit.log").read_text()
with (out / "models.tsv").open() as f:
    rows = list(csv.DictReader(f, delimiter="\t"))


def elapsed(job):
    ms, = re.findall(r"^time: (\d+)ms$", (out / f"{job}.log").read_text(), re.M)
    return ms


def audited(root):
    if f"AUDIT {root} [" not in audit or not re.search(
            rf"^{re.escape(root)}: \d+ constants \(0 banned\), \d+ imports \(0 banned\)$",
            audit, re.M):
        raise ValueError(root)


audited("Frontend.Integrated.replay")
for row in rows:
    row["induction"] = row["result"] if row["stage"] == "admitted" else "-"
    row["replay_ms"] = "-"
    if row["result"] == "proved":
        audited(row["job"] + ".censusSafe")
    if (row["entry"], row["model"]) == ("spock/examples/stock_ledger.spock", "lost_unit"):
        if row["induction"] != "unresolved" or (out / "stock.json").read_bytes() != (
                out / (row["job"] + ".json")).read_bytes():
            raise ValueError("unexpected replay input or induction outcome")
        row["ms"] = elapsed(row["job"])
        row["result"] = "replayed violation"
        row["replay_ms"] = elapsed("Replay")
    if row["stage"] == "admitted":
        print(row["entry"], row["model"], row["induction"], row["ms"], row["excluded"],
              row["result"], row["replay_ms"])

with (out / "integrated.tsv").open("w") as f:
    writer = csv.DictWriter(f, fieldnames=rows[0].keys(), delimiter="\t", lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
print(Counter(r["stage"] for r in rows))
print(Counter(r["result"] for r in rows))
for reason, n in sorted(Counter(r["reason"] for r in rows if r["result"] == "unsupported").items()):
    print(n, reason)
