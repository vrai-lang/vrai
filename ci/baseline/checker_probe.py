"""Offline comparison of strict receipts. Never fetch, restore or authorize an object."""

from __future__ import annotations

from dataclasses import dataclass
import json
from pathlib import Path
import re
import subprocess
import sys

from inventory import ROOT, canonical, require, sha256

WEIGHTS = b"ci/baseline/hosted-times.json"
REQUIRED = {
    b".github/workflows/strict-acceptance.yml", b"ci/baseline/justfile",
    b"formal/experimental/f0029/rust_search_stage.py", b"formal/experimental/f0029/b3.just",
    b"formal/TypedTLA/lean-toolchain",
}


def tree_digest(repo: Path, revision: str) -> str:
    """Cover the whole checker source area, including files outside the current import closure."""
    require(re.fullmatch("[0-9a-f]{40}", revision) is not None, "expected full checkout SHA")
    tree = subprocess.check_output([
        "git", "--no-replace-objects", "ls-tree", "-r", "-z", "--full-tree",
        revision + "^{commit}", "--", ".github", "formal", "ci", ".gitattributes", "justfile",
    ], cwd=repo)
    missing = REQUIRED.copy()
    records = []
    for record in tree.removesuffix(b"\0").split(b"\0"):
        meta, path = record.split(b"\t", 1)
        require(meta.startswith((b"100644 blob ", b"100755 blob ")), "indirect build input")
        missing.discard(path)
        # Only the shard planner reads this file. Never omit a link or an executable.
        if path != WEIGHTS or not meta.startswith(b"100644 "):
            records.append(record)
    require(not missing, f"missing build inputs: {sorted(missing)}")
    return sha256(b"\0".join(records))


@dataclass(frozen=True)
class Observation:
    revision: str
    key: str
    checker: str
    exporter: str
    spock: str


def observe(repo: Path, receipt: Path, image: str) -> Observation:
    record = json.loads(receipt.read_bytes())
    revision = record["session"]["revision"]
    install = record["installation"]
    require(install["built_from"] == revision, "receipt revision mismatch")
    require(re.fullmatch(r"ubuntu-[0-9]{2}\.[0-9]{2}-x64-[0-9]{8}\.[0-9]+\.[0-9]+", image) is not None,
            "expected versioned runner image, e.g. ubuntu-24.04-x64-20261129.29.1")
    tools = {name: install[name] for name in ("lean", "python", "sources")}
    outputs = {name: install["pins"][name] for name in ("checker", "exporter", "spock")}
    for digest in (*tools.values(), *outputs.values()):
        require(re.fullmatch("[0-9a-f]{64}", digest) is not None, "invalid digest")
    key = sha256(canonical({"schema": "checker-observation-v1", "tree": tree_digest(repo, revision),
                            "image": image, **tools}))
    return Observation(revision, key, **outputs)


def compare(left: Observation, right: Observation) -> dict:
    same_key = left.key == right.key
    same_checker = left.checker == right.checker
    return {
        "revisions": [left.revision, right.revision], "keys": [left.key, right.key],
        "same_inputs_observed": same_key, "same_checker": same_checker,
        "same_exporter": left.exporter == right.exporter, "same_spock": left.spock == right.spock,
        "conflicting_checker": same_key and not same_checker,
        "reuse_authorized": False,
    }


if __name__ == "__main__":
    before, image_before, after, image_after = sys.argv[1:]
    report = compare(observe(ROOT, Path(before), image_before), observe(ROOT, Path(after), image_after))
    print(json.dumps(report, indent=2))
    sys.exit(int(report["conflicting_checker"]))
