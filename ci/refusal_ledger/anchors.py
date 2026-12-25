"""Figures pinned outside any ledger or inventory file.

A corrupted inventory with its digest recomputed reconciles against itself, so the ledger
also checks each inventory against these constants. They come from the historical census of
the pinned snapshot (751 requests; 327 invariants, 42 step properties, 37 refinements and
151 temporal properties) and from the #586 README for both snapshots. Changing a snapshot
means changing this file in the same reviewed commit.
"""

from __future__ import annotations

from dataclasses import dataclass


@dataclass(frozen=True)
class Anchor:
    revision: str
    inventory_sha256: str
    identities: int
    kinds: dict[str, int]


ANCHORS: dict[str, Anchor] = {
    "pinned": Anchor(
        "8fa28feb63178f2a4ad68dd500343afe10a7ba20",
        "2b19640fc3c090b59e68be3f16b5e9f8289e3cd7807e2e94936eb73ea1902392", 264,
        {"assumptions": 162, "invariants": 327, "step_properties": 42, "properties": 151,
         "inductive": 24, "rankings": 8, "refines": 37}),
    "current": Anchor(
        "f43eaed74f3820f9f85fc8a578dba2cc03ef6a4c",
        "04fd61b5dd634768da043e5659512a6c8b7840f29cdf7f341f92d068dcc50cce", 294,
        {"assumptions": 163, "invariants": 374, "step_properties": 52, "properties": 155,
         "inductive": 28, "rankings": 8, "refines": 37}),
}
