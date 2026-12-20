"""Typed result rows and their aggregation for the #586 certification baseline.

One row per identity of one inventory. A row names the inventory digest, the snapshot
revision and the identity's source digest, so a receipt from another snapshot, or from
changed sources under the same name, cannot be aggregated. Aggregation fails on a
missing, duplicate or unknown row. Missing evidence is `unrun` or `unavailable`, never
success.

    rows.py unrun INVENTORY OUT        every identity as an unrun row
    rows.py aggregate INVENTORY ROWS OUT
"""

from __future__ import annotations

from collections import Counter
from dataclasses import asdict, dataclass
from enum import Enum
import json
from pathlib import Path
import sys
from typing import Any

from inventory import Inventory, InventoryError, load, write


class Outcome(str, Enum):
    """What one identity's run established, most specific first."""

    ORDINARY_RUST = "ordinary_rust"  # the Rust checker answered; nothing certified
    ENGINE_CERTIFICATE = "engine_certificate"  # a certificate bound to an actual engine run
    PROOF_ONLY = "proof_only"  # a checked proof with no engine run behind it
    UNSUPPORTED = "unsupported"  # refused: syntax or a construct outside the fragment
    LOAD_FAILURE = "load_failure"  # the source did not load or resolve
    RESOURCE_EXHAUSTED = "resource_exhausted"  # a state, memory or time budget stopped it
    OPEN_OBLIGATION = "open_obligation"  # ran, but an obligation is neither closed nor refuted
    VERIFIER_FAILURE = "verifier_failure"  # evidence was produced and did not check
    UNAVAILABLE = "unavailable"  # the path needed is not installed or not runnable here
    UNRUN = "unrun"  # selected and not yet attempted


ANSWERS = {Outcome.ORDINARY_RUST, Outcome.ENGINE_CERTIFICATE, Outcome.PROOF_ONLY}


class Verdict(str, Enum):
    SAFE = "safe"
    VIOLATION = "violation"  # a checked violation, with the failing request named


class RowError(Exception):
    """A row or a set of rows cannot be aggregated."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise RowError(message)


@dataclass(frozen=True)
class Stage:
    name: str
    wall: float
    peak_bytes: int


@dataclass(frozen=True)
class Row:
    snapshot: str
    revision: str
    inventory_sha256: str
    identity: str
    source_sha256: str
    outcome: Outcome
    verdict: Verdict | None
    failing_request: str | None
    requests: dict[str, Outcome]
    stages: tuple[Stage, ...]
    detail: str

    def to_json(self) -> dict[str, Any]:
        data = asdict(self)
        data["outcome"] = self.outcome.value
        data["verdict"] = self.verdict.value if self.verdict else None
        data["requests"] = {k: v.value for k, v in self.requests.items()}
        return data


FIELDS = {"snapshot", "revision", "inventory_sha256", "identity", "source_sha256", "outcome", "verdict",
          "failing_request", "requests", "stages", "detail"}


def parse(data: Any) -> Row:
    """Parse one JSON row, rejecting unknown fields, classes and inconsistent verdicts."""
    require(isinstance(data, dict) and set(data) == FIELDS, f"row fields differ: {sorted(set(data) ^ FIELDS)}")
    try:
        outcome = Outcome(data["outcome"])
        verdict = None if data["verdict"] is None else Verdict(data["verdict"])
        requests = {str(k): Outcome(v) for k, v in data["requests"].items()}
        stages = tuple(Stage(str(s["name"]), float(s["wall"]), int(s["peak_bytes"])) for s in data["stages"])
    except (ValueError, KeyError, TypeError, AttributeError) as error:
        raise RowError(f"malformed row {data.get('identity')}: {error}") from None
    row = Row(data["snapshot"], data["revision"], data["inventory_sha256"], data["identity"],
              data["source_sha256"], outcome, verdict, data["failing_request"], requests, stages,
              str(data["detail"]))
    require((outcome in ANSWERS) == (verdict is not None),
            f"{row.identity}: {outcome.value} must carry a verdict exactly when it is an answer")
    require((verdict is Verdict.VIOLATION) == (row.failing_request is not None),
            f"{row.identity}: a violation names its failing request, and only a violation does")
    return row


def unrun(inv: Inventory) -> list[Row]:
    digest = inv.digest()
    return [Row(inv.snapshot, inv.revision, digest, i.key, i.source_sha256, Outcome.UNRUN, None, None,
                {r: Outcome.UNRUN for r in i.requests}, (), "") for i in inv.identities]


def aggregate(inv: Inventory, rows: list[Row]) -> dict[str, Any]:
    """Reconciled totals for one snapshot. Never pools snapshots."""
    digest = inv.digest()
    expected = {i.key: i for i in inv.identities}
    seen: Counter[str] = Counter(r.identity for r in rows)
    duplicates = sorted(k for k, n in seen.items() if n > 1)
    require(not duplicates, f"duplicate rows: {duplicates[:5]}")
    unknown = sorted(seen.keys() - expected.keys())
    require(not unknown, f"rows for identities outside the inventory: {unknown[:5]}")
    missing = sorted(expected.keys() - seen.keys())
    require(not missing, f"missing rows: {missing[:5]} ({len(missing)} in all)")
    for row in rows:
        identity = expected[row.identity]
        require((row.snapshot, row.revision, row.inventory_sha256) == (inv.snapshot, inv.revision, digest),
                f"{row.identity}: row belongs to snapshot {row.snapshot} at {row.revision[:12]}, "
                f"inventory {row.inventory_sha256[:16]}, not {inv.snapshot} {digest[:16]}")
        require(row.source_sha256 == identity.source_sha256,
                f"{row.identity}: row was produced from other sources than this snapshot's")
        require(set(row.requests) == set(identity.requests),
                f"{row.identity}: request accounting differs from the inventory")
    outcomes = Counter(r.outcome.value for r in rows)
    answers = Counter(f"{r.outcome.value}:{r.verdict.value}" for r in rows if r.verdict)
    requests = Counter(o.value for r in rows for o in r.requests.values())
    stages: dict[str, dict[str, float]] = {}
    for row in rows:
        for stage in row.stages:
            total = stages.setdefault(stage.name, {"wall": 0.0, "peak_bytes": 0, "runs": 0})
            total["wall"] += stage.wall
            total["peak_bytes"] = max(total["peak_bytes"], stage.peak_bytes)
            total["runs"] += 1
    require(sum(outcomes.values()) == len(expected), "outcome totals do not reconcile")
    return {"snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": digest,
            "identities": len(expected), "outcomes": dict(sorted(outcomes.items())),
            "answers": dict(sorted(answers.items())), "requests": dict(sorted(requests.items())),
            "request_total": sum(len(i.requests) for i in inv.identities),
            "certified": outcomes[Outcome.ENGINE_CERTIFICATE.value] + outcomes[Outcome.PROOF_ONLY.value],
            "stages": stages}


def read_rows(path: Path) -> list[Row]:
    return [parse(json.loads(line)) for line in path.read_text().splitlines() if line.strip()]


def main(argv: list[str]) -> None:
    if argv[:1] == ["unrun"] and len(argv) == 3:
        inv = load(Path(argv[1]))
        out = Path(argv[2])
        require(not out.exists(), f"{out} exists")
        out.write_text("".join(json.dumps(r.to_json(), sort_keys=True) + "\n" for r in unrun(inv)))
        print(f"{len(inv.identities)} unrun rows for {inv.snapshot}")
    elif argv[:1] == ["aggregate"] and len(argv) == 4:
        result = aggregate(load(Path(argv[1])), read_rows(Path(argv[2])))
        write(Path(argv[3]), result)
        print(f"{result['snapshot']}: {result['identities']} identities, {result['outcomes']}")
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        sys.exit("needs Python 3.10 or later; set PYTHON")
    try:
        main(sys.argv[1:])
    except (RowError, InventoryError) as error:
        sys.exit(f"rows: {error}")
