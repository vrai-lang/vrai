"""Hosted-only invocation of the classifier owned by CL-corpus."""

from __future__ import annotations

import importlib
import os
from pathlib import Path
import re
import sys

from combine import decode, encode, header, validate
from evidence import collect, plan, prefix, publish
from partition import HERE, frozen, git, hosted, inputs, require, sha256
from inventory import InventoryError

PRODUCER = "ci/experimental/b0-compare"


def verify_tree(root: Path, committed: dict[str, bytes]) -> dict[str, str]:
    require("census.py" in committed, "missing #606 classifier at this revision")
    require(root.is_dir() and not root.is_symlink(), "missing classifier directory")
    manifest = {}
    for path in root.rglob("*"):
        require(not path.is_symlink(), "unexpected classifier link")
        if path.is_dir():
            continue
        name = path.relative_to(root).as_posix()
        require(re.fullmatch(r"[a-zA-Z0-9._/-]+", name) and name in committed and path.is_file()
                and path.read_bytes() == committed[name], "untracked or modified classifier input")
        manifest[name] = sha256(committed[name])
    require(manifest.keys() == committed.keys(), "incomplete classifier checkout")
    return manifest


def producer(revision: str):
    hosted()
    require(git("rev-parse", "HEAD").decode().strip() == revision, "wrong workflow revision")
    checkout = HERE.parents[2] / "census-producer"
    pinned = os.environ["PRODUCER_REVISION"]
    require(re.fullmatch("[0-9a-f]{40}", pinned) and
            git("-C", str(checkout), "rev-parse", "HEAD").decode().strip() == pinned,
            "wrong producer revision")
    root = checkout / PRODUCER
    require((root / "census.py").is_file(), "missing #606 classifier at this revision")
    tree = f"{pinned}:{PRODUCER}"
    names = git("-C", str(checkout), "ls-tree", "-r", "--name-only", "-z", tree).decode().split("\0")
    committed = {name: git("-C", str(checkout), "cat-file", "blob", f"{tree}/{name}") for name in names if name}
    require({"census_fairness.py", "eligibility.py"} <= committed.keys(), "missing classifier inputs")
    manifest = verify_tree(root, committed)
    sys.path.insert(0, str(root))
    module = importlib.import_module("census")
    require(Path(module.__file__) == root / "census.py", "unexpected classifier module")
    return manifest, module


def main(action: str) -> None:
    hosted()
    require(action in ("shard", "aggregate"), "unknown census action")
    if action == "aggregate":
        require(os.getenv("SHARD_STATUS") == "success", "census shards incomplete, rerun all jobs")
    temp = Path(os.environ["RUNNER_TEMP"])
    revision = os.environ["GITHUB_SHA"]
    run, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    count = int(os.environ["SHARDS"])
    group = frozen()
    manifest, classifier = producer(revision)
    catalog = decode(encode(classifier.catalog()))
    expected = header(group, revision, sha256(encode(manifest)), catalog)
    assignment = plan(group, expected, count)
    if action == "shard":
        slot = int(os.environ["SLOT"])
        require(slot in range(count), "invalid census slot")
        rows = []
        for key in assignment["slots"][slot]:
            decision = decode(encode(classifier.classify(*inputs(group, key))))
            validate(decision, catalog)
            rows.append({**group.metadata(key), **decision})
        data = encode(dict(expected, identities=rows))
        with (temp / "inventory.json").open("xb") as output:
            output.write(data)
        name = prefix(run, attempt, assignment) + f"{slot}-{sha256(data)}"
        with open(os.environ["GITHUB_OUTPUT"], "a", encoding="ascii") as output:
            print(f"artifact={name}", file=output)
    else:
        document, receipts = collect(temp / "incoming", group, expected, count, run, attempt)
        publish(temp / "results", document, assignment, manifest, receipts,
                harmless=set(classifier.HARMLESS), producer_revision=os.environ["PRODUCER_REVISION"])
        with open(os.environ["GITHUB_STEP_SUMMARY"], "ab") as output:
            output.write((temp / "results/report.md").read_bytes())


if __name__ == "__main__":
    try:
        main(sys.argv[1])
    except InventoryError as exc:
        sys.exit(str(exc))
