"""Elapsed seconds from GitHub jobs. Runner time sums concurrent job durations."""

from datetime import datetime
import json
from pathlib import Path
import subprocess
import sys


def delta(start: str, end: str) -> int:
    return int((datetime.fromisoformat(end) - datetime.fromisoformat(start)).total_seconds())


def get(run: int) -> dict:
    return json.loads(subprocess.check_output([
        "gh", "run", "view", str(run), "--repo", "vrai-lang/vrai", "--json",
        "createdAt,updatedAt,headSha,conclusion,event,attempt,jobs",
    ]))


def runner(jobs: list[dict]) -> int:
    return sum(delta(j["startedAt"], j["completedAt"]) for j in jobs if j["conclusion"] != "skipped")


def arm(run: dict, prefix: str) -> dict:
    jobs = [j for j in run["jobs"] if j["name"].startswith(prefix)]
    build, = [j for j in jobs if j["name"] == prefix + "build"]
    shards = [j for j in jobs if j["name"].startswith(prefix + "verify (")]
    final, = [j for j in jobs if j["name"] == prefix + "aggregate"]
    if len(shards) != 12 or any(j["conclusion"] != "success" for j in [build, *shards, final]):
        raise ValueError(f"incomplete {prefix} measurements")
    latest = max(shards, key=lambda j: j["completedAt"])
    return dict(runner_s=runner(jobs), build_s=runner([build]), last=latest["name"],
                last_s=runner([latest]), shards_runner_s=runner(shards), aggregate_s=runner([final]),
                through_aggregate_s=delta(run["createdAt"], final["completedAt"]))


def measure(pair: dict, producer: dict) -> dict:
    if any(r["event"] != "push" or r["conclusion"] != "success" or r["attempt"] != 1
           for r in (pair, producer)):
        raise ValueError("expected two successful first attempts")
    cold, warm = (arm(pair, mode + " / ") for mode in ("cold", "warm"))
    seed_s, pair_s = runner(producer["jobs"]), runner(pair["jobs"])
    return dict(revision=pair["headSha"], cold=cold, warm=warm, producer_runner_s=seed_s,
                pair_runner_s=pair_s, experiment_runner_s=seed_s + pair_s,
                paired_elapsed_s=delta(pair["createdAt"], pair["updatedAt"]),
                arm_savings_s=cold["through_aggregate_s"] - warm["through_aggregate_s"],
                runner_savings_s=cold["runner_s"] - warm["runner_s"])


if __name__ == "__main__":
    pin = json.loads(Path(__file__).with_name("trial.json").read_bytes())
    seed = get(pin["run"])
    if seed["headSha"] != pin["sha"]:
        raise ValueError("wrong seed revision")
    print(json.dumps(measure(get(int(sys.argv[1])), seed), indent=2))
