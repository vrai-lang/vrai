"""Frozen census inputs and deterministic sharding. No eligibility rules."""

from __future__ import annotations

from dataclasses import asdict, dataclass
import json
import os
from pathlib import Path
import sys
from typing import Any

HERE = Path(__file__).resolve().parent
BASELINE = HERE.parents[1] / "baseline"
sys.path.insert(0, str(BASELINE))
from inventory import Identity, Inventory, canonical, git, load, require, sha256  # noqa: E402

Key = tuple[str, str, str]
PINS = {
    "current": ("f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c",
                "04fd61b5dd634768da043e5659512a6c8b7840f29cdf7f341f92d068dcc50cce", 294),
    "pinned": ("8fa28feb63178f2a4ad68dd500343afe10a7ba20",
               "2b19640fc3c090b59e68be3f16b5e9f8289e3cd7807e2e94936eb73ea1902392", 264),
}


def hosted() -> None:
    require(sys.platform == "linux" and os.getenv("GITHUB_ACTIONS") == "true"
            and os.getenv("RUNNER_ENVIRONMENT") == "github-hosted" and os.getenv("RUNNER_OS") == "Linux",
            "the corpus census requires a GitHub-hosted Linux runner")


@dataclass(frozen=True)
class Population:
    snapshots: dict[str, dict[str, Any]]
    identities: dict[Key, Identity]

    def metadata(self, key: Key) -> dict[str, str]:
        snapshot, entry, model = key
        return {"snapshot": snapshot, "entry": entry, "model": model,
                "revision": self.snapshots[snapshot]["revision"],
                "source_sha256": self.identities[key].source_sha256}

    def slots(self, count: int) -> list[list[Key]]:
        require(type(count) is int and 1 <= count <= min(32, len(self.identities)), "invalid shard count")
        ordered = sorted(self.identities)
        return [ordered[slot::count] for slot in range(count)]


def population(inventories: dict[str, Inventory], pins: dict[str, tuple[str, str, int]]) -> Population:
    require(inventories.keys() == pins.keys(), "unexpected set of snapshots")
    snapshots, identities = {}, {}
    for name, inv in inventories.items():
        revision, digest, size = pins[name]
        require((inv.snapshot, inv.revision, inv.digest(), len(inv.identities)) == (name, revision, digest, size),
                f"{name}: snapshot differs from freeze")
        snapshots[name] = dict(revision=revision, inventory_sha256=digest, count=size)
        for identity in inv.identities:
            key = name, identity.entry, identity.model
            require(key not in identities, "duplicate frozen identity")
            paths = [f.path for f in identity.graph]
            require(paths and paths[0] == identity.entry and len(paths) == len(set(paths)),
                    "missing entry or duplicate graph path")
            sources = [[f.path, f.sha256] for f in identity.graph]
            require(sha256(canonical(sources)) == identity.source_sha256, "wrong graph digest")
            identities[key] = identity
    return Population(snapshots, identities)


def frozen() -> Population:
    hosted()
    return population({name: load(BASELINE / "snapshots" / f"{name}.json") for name in PINS}, PINS)


def sources(identity: Identity, files: dict[str, bytes]) -> dict[str, bytes]:
    require(files.keys() == {f.path for f in identity.graph}, "source file set differs from inventory")
    for file in identity.graph:
        require(sha256(files[file.path]) == file.sha256, "source bytes differ from inventory")
    return files


def inputs(group: Population, key: Key) -> tuple[str, dict, dict[str, bytes]]:
    hosted()
    inv = group.identities[key]
    revision = group.snapshots[key[0]]["revision"]
    files = {f.path: git("cat-file", "blob", f"{revision}:spock/{f.path}") for f in inv.graph}
    # Materialize the same arrays the producer would get from the #586 JSON.
    return key[0], json.loads(canonical(asdict(inv))), sources(inv, files)
