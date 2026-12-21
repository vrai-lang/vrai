"""Corpus comparison report for the frozen static eligibility list.

Recomputes the frozen eligibility from the pinned snapshots, requires it to
match the committed list byte for byte, and writes one row per identity. For an
eligible identity the paired contract run belongs here; none exists in the
frozen list, and a nonempty list fails closed rather than pass without a pair.
"""
from __future__ import annotations

from hashlib import sha256
import json
from pathlib import Path
import subprocess
import sys

import eligibility
import pairing

HERE = Path(__file__).resolve().parent
COLUMNS = ("legacy_verdict", "source_verdict", "receipt_contract", "wall_s", "peak_bytes", "receipt_bytes")


def main(out: Path) -> int:
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=HERE, text=True).strip())
    fresh = eligibility.canonical(eligibility.survey(root, "HEAD"))
    frozen = (HERE / "eligibility.json").read_bytes()
    if fresh != frozen:
        print("recomputed eligibility differs from the frozen file", file=sys.stderr)
        return 1
    pins = dict(line.split()[::-1] for line in (HERE / "SHA256SUMS").read_text().splitlines())
    for name in ("eligible.json", "eligibility.json", "rule.md", "eligibility.py"):
        if sha256((HERE / name).read_bytes()).hexdigest() != pins[name]:
            print(f"{name} differs from SHA256SUMS", file=sys.stderr)
            return 1
    rows = json.loads(frozen)["identities"]
    eligible = json.loads((HERE / "eligible.json").read_bytes())["identities"]
    report = []
    for r in rows:
        report.append(dict(snapshot=r["snapshot"], entry=r["entry"], model=r["model"],
                           source_sha256=r["source_sha256"], eligible=r["eligible"],
                           exclusion=None if r["eligible"] else f"{r['first_failed_clause']}: {r['detail']}",
                           **{c: None for c in COLUMNS}, disagreement=None))
    counts = {}
    for s in eligibility.SNAPSHOTS:
        mine = [r for r in rows if r["snapshot"] == s]
        by: dict[str, int] = {}
        for r in mine:
            key = "eligible" if r["eligible"] else r["first_failed_clause"]
            by[key] = by.get(key, 0) + 1
        counts[s] = dict(identities=len(mine), eligible=sum(r["eligible"] for r in mine),
                         paired_runs=0, disagreements=0, excluded_by_first_clause=dict(sorted(by.items())))
    out.mkdir(parents=True, exist_ok=True)
    (out / "comparison.json").write_text(json.dumps(dict(counts=counts, identities=report), indent=1, sort_keys=True) + "\n")
    lines = ["# B0 corpus comparison", "", "| Snapshot | Identities | Eligible | Paired runs | Disagreements |", "|---|---:|---:|---:|---:|"]
    for s, c in counts.items():
        lines.append(f"| {s} | {c['identities']} | {c['eligible']} | {c['paired_runs']} | {c['disagreements']} |")
    lines += ["", "First failed clause (all excluded identities):", "", "| Snapshot | Clause | Identities |", "|---|---|---:|"]
    for s, c in counts.items():
        for k, v in c["excluded_by_first_clause"].items():
            lines.append(f"| {s} | {k} | {v} |")
    if not eligible:
        lines += ["", "Zero eligible identities. No contract pair ran. This is a statement about this corpus only",
                  "and gives no evidence that the B0 contract generalizes to any other model."]
    (out / "comparison.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    if eligible:
        print("eligible identities exist but no paired runner is provided", file=sys.stderr)
        return 1
    return 0


def controls(path: Path, out: Path) -> int:
    """Report the disclosed positive and negative controls. These are not corpus identities."""
    rows = json.loads(path.read_text())
    problems = pairing.verify(rows)
    lines = ["# B0 paired comparison, disclosed controls", "",
             "| Model | Contract | Strict exit | Source verdict | Legacy verdict | Wall s | Peak bytes | Receipt bytes | Disagreement |",
             "|---|---|---:|---|---|---:|---:|---:|---|"]
    for r in rows:
        if r.get("model") not in pairing.EXPECT:
            continue
        p = pairing.recompute(r)
        contract = (r["report"].get("claim") or {}).get("contract")
        lines.append(f"| {r['model']} | {contract} | {r['strict_exit']} | {r['report'].get('verdict')} | "
                     f"{p['legacy_verdict'] if p else 'no pair (recording contract)'} | {r['wall_s']} | {r['peak_bytes']} | "
                     f"{r['receipt_bytes']} | {(p['disagreement'] or 'none') if p else 'n/a'} |")
    lines += ["", f"Control problems: {len(problems)}"] + [f"* {x}" for x in problems]
    lines += ["", "Controls outside the corpus; no corpus result follows from them."]
    out.mkdir(parents=True, exist_ok=True)
    (out / "controls.md").write_text("\n".join(lines) + "\n")
    print("\n".join(lines))
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(controls(Path(sys.argv[2]), Path(sys.argv[3])) if sys.argv[1] == "controls" else main(Path(sys.argv[1])))
