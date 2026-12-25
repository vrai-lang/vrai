"""Compare a v1.1 ledger with what the Rust engine reports. Observed evidence, never a verdict.

    python3 -B differential.py LEDGER SPOCK

A `safe` row is about safety within its scope, so it agrees with `ok`, and with a property or
step property failure when the row excludes that setting. A `violation` row agrees with an
invariant, fault or deadlock report whose shortest trace has the same length. State counts must
match too, unless the engine reduced by symmetry or stopped early.
"""
import csv
import json
import subprocess
import sys
from collections import Counter
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

sys.path.append(str(Path(__file__).resolve().parents[1]))
from worker_limit import limited  # noqa: E402

ROOT = Path(__file__).resolve().parents[5]
EXCUSED = {"property": "properties", "step_property": "step_properties"}


def judge(row: dict[str, str], spock: Path) -> tuple[str, str]:
    r = subprocess.run([spock, "check", row["entry"], "--model", row["model"], "--json", "--no-cache",
                        "--workers", "2"], cwd=ROOT, capture_output=True, text=True, timeout=600)
    seen = json.loads(r.stdout)
    kind, count, length = seen["outcome"]["kind"], seen["distinct"], len(seen["trace"])
    note = f"{kind}, {count} states, trace {length}"
    if kind == "error":
        return "engine refuses", seen["outcome"]["message"]
    if row["outcome"] == "violation":
        same = kind not in {"ok", *EXCUSED} and length == int(row["states"])
        return ("agrees" if same else "DISAGREES"), note
    if kind in EXCUSED:
        excused = f"{EXCUSED[kind]}@" in row["exclusions"] or "refines@" in row["exclusions"]
        return ("agrees, excluded setting fails" if excused else "DISAGREES"), note
    if kind != "ok":
        return "DISAGREES", note
    if count == int(row["states"]):
        return "agrees", note
    reduced = "symmetry@" in row["exclusions"] and count < int(row["states"])
    return ("agrees, engine reduces by symmetry" if reduced else "DISAGREES"), note


def main() -> None:
    ledger, spock = Path(sys.argv[1]), Path(sys.argv[2]).resolve()
    with ledger.open() as f:
        rows = [r for r in csv.DictReader(f, delimiter="\t") if r["outcome"] in {"safe", "violation"}]
    with ThreadPoolExecutor(limited(6)) as pool:
        found = list(pool.map(lambda r: judge(r, spock), rows))
    for row, (result, note) in zip(rows, found, strict=True):
        print(result, row["entry"], row["model"], row["outcome"], row["states"], note, sep="\t")
    counts = Counter(result for result, _ in found)
    print(dict(counts))
    raise SystemExit("DISAGREES" in counts)


if __name__ == "__main__":
    main()
