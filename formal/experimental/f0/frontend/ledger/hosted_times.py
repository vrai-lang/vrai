"""Wall time of the CLI in a complete hosted baseline. For scheduling only."""
from hashlib import sha256
import json
from pathlib import Path
import re
import subprocess
import tempfile

import general

HERE = Path(__file__).resolve().parent
TIMES = HERE / "hosted-times.json"
TREE = general.Tree(HERE.parents[4])
Key = tuple[str, str]


def unique(pairs: list[tuple]) -> dict:
    result = dict(pairs)
    if len(result) != len(pairs):
        raise SystemExit("duplicate key in hosted timings")
    return result


def validated(data: dict, keys: list[Key]) -> dict[Key, int]:
    if (set(data) != {"run", "commit", "policy", "census_sha256", "ms"}
            or type(data["run"]) is not int or data["run"] <= 0
            or not re.fullmatch("[0-9a-f]{40}", data["commit"])
            or not re.fullmatch("[0-9a-f]{64}", data["policy"])):
        raise SystemExit("invalid hosted timings provenance")
    # Bind the sources and imports as well as the exact entry/model pairs. A change
    # to proof search is itself a reason to run with the previous costs.
    ms = data["ms"]
    if (data["census_sha256"] != sha256(TREE.here(general.CENSUS)).hexdigest()
            or not isinstance(ms, dict) or set(ms) != {f"{e}::{m}" for e, m in keys}):
        raise SystemExit("stale hosted timings for this corpus")
    if any(type(t) is not int or t <= 0 for t in ms.values()):
        raise SystemExit("invalid hosted duration")
    return {(e, m): ms[f"{e}::{m}"] for e, m in keys}


def read(keys: list[Key]) -> dict[Key, int]:
    if not TIMES.exists():
        raise SystemExit("baseline quick needs hosted-times.json from a complete baseline")
    return validated(json.loads(TIMES.read_bytes(), object_pairs_hook=unique), keys)


def collect(found: Path, run: int, commit: str, keys: list[Key]) -> dict:
    policy = general.policy_of(TREE, commit)
    costs = {}
    for path in found.glob("f0-baseline-shard-*/row-*.json"):
        row = json.loads(path.read_bytes(), object_pairs_hook=unique)
        key = f"{row['entry']}::{row['model']}"
        if (key in costs or row.get("commit") != commit or row.get("policy") != policy
                or "error" in row or not row.get("result") or "partial" in row):
            raise SystemExit(f"duplicate, failed, partial or mismatched timing for {key}")
        # attempts-*.jsonl can have several lines or none. ms spans the entire request.
        costs[key] = row["ms"]
    data = dict(run=run, commit=commit, policy=policy,
                census_sha256=sha256(TREE.at(commit, general.CENSUS)).hexdigest(), ms=costs)
    validated(data, keys)
    return data


def refresh(run: int, keys: list[Key]) -> None:
    if TIMES.exists() and run < json.loads(TIMES.read_bytes())["run"]:
        raise SystemExit("refusing to replace hosted timings with an older run")
    info = general.GhCli().json(f"actions/runs/{run}")
    if (info["status"] != "completed" or info["conclusion"] not in ("success", "failure")
            or info["path"] not in (general.WORKFLOW, ".github/workflows/f0-corpus.yml")):
        raise SystemExit("expected a finished f0 baseline")
    with tempfile.TemporaryDirectory() as tmp:
        subprocess.run(["gh", "run", "download", str(run), "-R", general.REPO,
                        "-p", "f0-baseline-shard-*", "-D", tmp], check=True)
        data = collect(Path(tmp), run, info["head_sha"], keys)
    TIMES.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")
