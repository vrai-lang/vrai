"""Aggregate route_check shards into the cross-check table. Fails when the shard set is incomplete."""
from __future__ import annotations

import collections
import json
from pathlib import Path
import sys

import frozen


def mismatches(rows: list[dict], inventory: list[dict]) -> list[str]:
    """Every way the shard rows depart from the frozen inventory, as one line each."""
    want = {frozen.key(i): i for i in inventory}
    got: dict[tuple, list[dict]] = {}
    for r in rows:
        got.setdefault(frozen.key(r), []).append(r)
    out = [f"unexpected identity {k}" for k in sorted(set(got) - set(want))]
    out += [f"missing identity {k}" for k in sorted(set(want) - set(got))]
    out += [f"duplicate identity {k}" for k, v in sorted(got.items()) if len(v) > 1]
    for k in sorted(set(want) & set(got)):
        i, r = want[k], got[k][0]
        for mine, theirs in (("revision", "revision"), ("source_sha256", "source_sha256"),
                             ("static_eligible", "eligible"), ("static_clause", "first_failed_clause")):
            if mine == "source_sha256" and r.get(mine) is None and r.get("route") == "load-failure":
                continue  # the exporter gave no graph to hash; counted as unverified in the report
            if r.get(mine) != i[theirs]:
                out.append(f"{mine} differs for {k}")
    return out


def main(folder: Path, expected: int) -> int:
    rows = []
    for f in sorted(folder.glob("**/route-*.jsonl")):
        rows += [json.loads(l) for l in f.read_text().splitlines() if l]
    inventory, digest = frozen.load()
    bad = mismatches(rows, inventory)
    if len(inventory) != expected or bad:
        print(f"shards differ from the frozen inventory {digest} ({len(inventory)} identities, expected {expected}): "
              f"{len(bad)} mismatches", file=sys.stderr)
        print("\n".join(bad[:20]), file=sys.stderr)
        return 1
    unverified = sum(r.get("source_sha256") is None for r in rows)
    lines = ["# Static rule against the installed route", "", f"Frozen inventory sha256 {digest}, {len(rows)} identities.",
             f"Graph bytes matched the frozen source digest for {len(rows) - unverified}; "
             f"{unverified} load failures gave no graph to hash.", "",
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
        t = collections.Counter((r["snapshot"], r["route"], r["cli_state"], r.get("cli_exit"), r.get("cli_stage"),
                                 r["cli_past_continuation_gate"]) for r in rows)
        lines += ["", "Strict CLI (up to 90 s each): snapshot, route, state, exit, stage, past continuation gate", "",
                  "| Snapshot | Route | State | Exit | Stage | Past gate | Identities |", "|---|---|---|---:|---|---|---:|"]
        for (s, rt, st, ex, sg, g), n in sorted(t.items(), key=str):
            lines.append(f"| {s} | {rt} | {st} | {ex} | {sg} | {'unknown' if g is None else g} | {n} |")
    if any("cli_state" in x for x in rows):
        why = collections.Counter((x["snapshot"], x.get("cli_exit"), x.get("cli_verdict"), (x.get("cli_reason") or "")[:100]) for x in rows)
        lines += ["", "Strict CLI outcome by verdict and refusal text (first 100 characters):", "",
                  "| Snapshot | Exit | Verdict | Refusal | Identities |", "|---|---:|---|---|---:|"]
        for (sn, ex, vd, rs), n in sorted(why.items(), key=lambda kv: (-kv[1], str(kv[0]))):
            lines.append(f"| {sn} | {ex} | {vd} | {rs.replace('|', '/')} | {n} |")
    decoder = [r for r in rows if r.get("cli_stage") == "decoder-divergence"]
    if any("cli_state" in r for r in rows):
        lines += ["", f"Decoder divergences (verifier leaf failed after the continuation gate): {len(decoder)}", ""]
        for r in decoder:
            lines.append(f"* {r['snapshot']} {r['entry']} {r['model']} leaf={r['cli_leaf']} route={r['route']} "
                         f"exit={r['cli_exit']}: {r['cli_detail'][:1500]}")
    leaf = [r for r in rows if r.get("cli_detail") and r.get("cli_stage") != "decoder-divergence"]
    if leaf:
        lines += ["", "Verifier leaf failures, full text (first 1500 characters):", ""]
        for r in leaf:
            lines.append(f"* {r['snapshot']} {r['entry']} {r['model']} route={r['route']} exit={r['cli_exit']}: {r['cli_detail'][:1500]}")
    fails = collections.Counter(r["detail"][:60] for r in rows if r["route"] == "load-failure")
    if fails:
        lines += ["", "Load failures by detail:"] + [f"* {k}: {v}" for k, v in fails.most_common(15)]
    (folder / "route-crosscheck.md").write_text("\n".join(lines) + "\n")
    (folder / "route-crosscheck.json").write_text(json.dumps(rows, sort_keys=True, indent=1) + "\n")
    print("\n".join(lines))
    return 0


if __name__ == "__main__":
    sys.exit(main(Path(sys.argv[1]), int(sys.argv[2])))
