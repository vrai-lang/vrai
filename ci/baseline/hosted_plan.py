"""Plan a bounded GitHub-hosted run from frozen inventories and measured costs."""

from __future__ import annotations

import json
from pathlib import Path
from dataclasses import dataclass

from inventory import Inventory, PIN, canonical, load, require, sha256
from rows import Row, RunPath, aggregate, read_rows

HERE = Path(__file__).resolve().parent
SNAPSHOTS = {"current": ("f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c", 294), "pinned": (PIN, 264)}
TARGET_SECONDS = 150 * 60
Key = tuple[str, str]


@dataclass
class Cohort:
    inventory: Inventory
    digest: str
    baseline: dict[str, Row]
    rows_sha256: str


def cohorts() -> dict[str, Cohort]:
    result = {}
    for name, (revision, size) in SNAPSHOTS.items():
        inv = load(HERE / "snapshots" / f"{name}.json")
        require((inv.snapshot, inv.revision, len(inv.identities)) == (name, revision, size),
                "unexpected snapshot, revision or population")
        path = HERE / "results/strict" / name / "rows.jsonl"
        rows = read_rows(path)
        aggregate(inv, rows)
        baseline = {r.identity: r for r in rows if r.path is RunPath.CERTIFIED_RUN}
        require(len(baseline) == size, "baseline identities are not unique")
        result[name] = Cohort(inv, inv.digest(), baseline, sha256(path.read_bytes()))
    return result


def weights(groups: dict[str, Cohort]) -> dict[Key, int]:
    # This optional, reviewed file is produced by the last complete hosted run.
    path = HERE / "hosted-times.json"
    prior = json.loads(path.read_bytes()) if path.exists() else None
    costs = {}
    for name, group in groups.items():
        if prior is not None:
            require(prior[name]["inventory"] == group.digest and
                    set(prior[name]["seconds"]) == set(group.baseline), "stale hosted timings")
        for key, row in group.baseline.items():
            # Old refusals are much faster than a full verification. Budget at least
            # 100 seconds for newly admitted models until hosted data is available.
            seconds = (prior[name]["seconds"][key] if prior is not None else
                       max(100, round(sum(s.wall for s in row.stages))))
            require(type(seconds) is int and seconds > 0, "invalid duration")
            costs[name, key] = seconds
    return costs


def schedule(costs: dict[Key, int], count: int) -> list[list[Key]]:
    require(1 <= count <= min(len(costs), 64), "invalid shard count")
    shards: list[list[Key]] = [[] for _ in range(count)]
    totals = [0] * count
    for key in sorted(costs, key=lambda k: (-costs[k], k)):
        slot = min(range(count), key=lambda i: (totals[i], len(shards[i]), i))
        shards[slot].append(key)
        totals[slot] += costs[key]
    require(max(totals) <= TARGET_SECONDS, "predicted shard exceeds 150 minutes, increase shard count")
    return shards


def plan(groups: dict[str, Cohort], count: int) -> dict:
    costs = weights(groups)
    shards = schedule(costs, count)
    return {"inventories": {n: {"sha256": g.digest, "revision": g.inventory.revision,
                                "baseline_sha256": g.rows_sha256} for n, g in groups.items()},
            "shards": [[[name, key] for name, key in shard] for shard in shards],
            "seconds": [sum(costs[k] for k in shard) for shard in shards]}


if __name__ == "__main__":
    import sys

    result = plan(cohorts(), int(sys.argv[1]))
    print("plan", sha256(canonical(result)))
    for slot, shard in enumerate(result["shards"]):
        print(slot, len(shard), result["seconds"][slot], "seconds")
