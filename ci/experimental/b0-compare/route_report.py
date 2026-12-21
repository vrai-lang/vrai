"""Aggregate route_check shards into the cross-check table. Fails when the shard set is incomplete."""
from __future__ import annotations

import collections
import json
from pathlib import Path
import sys


def main(folder: Path, expected: int) -> int:
    rows = []
    for f in sorted(folder.glob("**/route-*.jsonl")):
        rows += [json.loads(l) for l in f.read_text().splitlines() if l]
    keys = {(r["snapshot"], r["entry"], r["model"]) for r in rows}
    if len(rows) != expected or len(keys) != expected:
        print(f"incomplete: {len(rows)} rows, {len(keys)} distinct, expected {expected}", file=sys.stderr)
        return 1
    lines = ["# Static rule against the installed route", "",
             "| Snapshot | Static first clause | Route | Identities |", "|---|---|---|---:|"]
    tab = collections.Counter((r["snapshot"], r["static_clause"] or "eligible", r["route"]) for r in rows)
    for (s, c, rt), n in sorted(tab.items()):
        lines.append(f"| {s} | {c} | {rt} | {n} |")
    dis_over = [r for r in rows if r["static_eligible"] and r["route"] != "source"]
    dis_under = [r for r in rows if not r["static_eligible"] and r["route"] == "source"]
    lines += ["", f"Static eligible but route is not source: {len(dis_over)}",
              f"Static excluded but route selects source: {len(dis_under)}"]
    for r in dis_over + dis_under:
        lines.append(f"* {r['snapshot']} {r['entry']} {r['model']} static={r['static_clause'] or 'eligible'} route={r['route']}")
    if any("cli_state" in r for r in rows):
        t = collections.Counter((r["snapshot"], r["route"], r["cli_state"], r.get("cli_exit"), r["cli_past_continuation_gate"]) for r in rows)
        lines += ["", "Strict CLI (up to 90 s each): snapshot, route, state, exit, past continuation gate", "",
                  "| Snapshot | Route | State | Exit | Past gate | Identities |", "|---|---|---|---:|---|---:|"]
        for (s, rt, st, ex, g), n in sorted(t.items(), key=str):
            lines.append(f"| {s} | {rt} | {st} | {ex} | {g} | {n} |")
    if any("cli_state" in x for x in rows):
        why = collections.Counter((x["snapshot"], x.get("cli_exit"), x.get("cli_verdict"), (x.get("cli_reason") or "")[:100]) for x in rows)
        lines += ["", "Strict CLI outcome by verdict and refusal text (first 100 characters):", "",
                  "| Snapshot | Exit | Verdict | Refusal | Identities |", "|---|---:|---|---|---:|"]
        for (sn, ex, vd, rs), n in sorted(why.items(), key=lambda kv: (-kv[1], str(kv[0]))):
            lines.append(f"| {sn} | {ex} | {vd} | {rs.replace('|', '/')} | {n} |")
    fails = collections.Counter(r["detail"][:60] for r in rows if r["route"] == "load-failure")
    if fails:
        lines += ["", "Load failures by detail:"] + [f"* {k}: {v}" for k, v in fails.most_common(15)]
    (folder / "route-crosscheck.md").write_text("\n".join(lines) + "\n")
    (folder / "route-crosscheck.json").write_text(json.dumps(rows, sort_keys=True, indent=1) + "\n")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), int(sys.argv[2])))
