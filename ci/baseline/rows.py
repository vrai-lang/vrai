"""Typed result rows and their aggregation for the #586 certification baseline.

One row per identity and path of one inventory. The paths are the ordinary Rust check
(`rust`), a certificate bound to an actual engine run (`certified_run`) and proof-only
certification (`certify`). A row names the inventory digest, the snapshot
revision and the identity's source digest, so a receipt from another snapshot, or from
changed sources under the same name, cannot be aggregated. Aggregation fails on a
missing, duplicate or unknown row. Missing evidence is `unrun` or `unavailable`, never
success.

    rows.py unrun INVENTORY OUT        every identity and path as an unrun row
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


class RunPath(str, Enum):
    RUST = "rust"
    CERTIFIED_RUN = "certified_run"
    CERTIFY = "certify"


# The answer each path can give. Proof-only certification answers engine_certificate only
# when its report says an engine run is bound to the evidence.
PATH_ANSWERS = {RunPath.RUST: {Outcome.ORDINARY_RUST}, RunPath.CERTIFIED_RUN: {Outcome.ENGINE_CERTIFICATE},
                RunPath.CERTIFY: {Outcome.PROOF_ONLY, Outcome.ENGINE_CERTIFICATE}}


class Status(str, Enum):
    """One request's standing after one path. Only `established` is success."""

    ESTABLISHED = "established"
    REFUTED = "refuted"
    OPEN = "open"  # attempted, neither established nor refuted (including a stop elsewhere)
    REFUSED = "refused"  # the path does not support this request
    NOT_CHECKED = "not_checked"  # the path never looks at this request
    UNRUN = "unrun"


MANDATORY = "mandatory:"  # prefix of a failing check that is not a request: typing, deadlock, fault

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
    path: RunPath
    outcome: Outcome
    verdict: Verdict | None
    failing_request: str | None
    requests: dict[str, Status]
    stages: tuple[Stage, ...]
    detail: str

    def to_json(self) -> dict[str, Any]:
        data = asdict(self)
        data["path"] = self.path.value
        data["outcome"] = self.outcome.value
        data["verdict"] = self.verdict.value if self.verdict else None
        data["requests"] = {k: v.value for k, v in self.requests.items()}
        return data


FIELDS = {"snapshot", "revision", "inventory_sha256", "identity", "source_sha256", "path", "outcome", "verdict",
          "failing_request", "requests", "stages", "detail"}


def parse(data: Any) -> Row:
    """Parse one JSON row, rejecting unknown fields, classes and inconsistent verdicts."""
    require(isinstance(data, dict) and set(data) == FIELDS, f"row fields differ: {sorted(set(data) ^ FIELDS)}")
    try:
        path = RunPath(data["path"])
        outcome = Outcome(data["outcome"])
        verdict = None if data["verdict"] is None else Verdict(data["verdict"])
        requests = {str(k): Status(v) for k, v in data["requests"].items()}
        stages = tuple(Stage(str(s["name"]), float(s["wall"]), int(s["peak_bytes"])) for s in data["stages"])
    except (ValueError, KeyError, TypeError, AttributeError) as error:
        raise RowError(f"malformed row {data.get('identity')}: {error}") from None
    row = Row(data["snapshot"], data["revision"], data["inventory_sha256"], data["identity"],
              data["source_sha256"], path, outcome, verdict, data["failing_request"], requests, stages,
              str(data["detail"]))
    require(outcome not in ANSWERS or outcome in PATH_ANSWERS[path],
            f"{row.identity}: the {path.value} path cannot answer {outcome.value}")
    require((outcome in ANSWERS) == (verdict is not None),
            f"{row.identity}: {outcome.value} must carry a verdict exactly when it is an answer")
    require((verdict is Verdict.VIOLATION) == (row.failing_request is not None),
            f"{row.identity}: a violation names its failing request, and only a violation does")
    if outcome not in ANSWERS:
        require(Status.ESTABLISHED not in requests.values(),
                f"{row.identity}: {outcome.value} cannot establish a request")
    return row


def unrun(inv: Inventory) -> list[Row]:
    digest = inv.digest()
    return [Row(inv.snapshot, inv.revision, digest, i.key, i.source_sha256, path, Outcome.UNRUN, None, None,
                {r: Status.UNRUN for r in i.requests}, (), "") for i in inv.identities for path in RunPath]


def aggregate(inv: Inventory, rows: list[Row]) -> dict[str, Any]:
    """Reconciled totals for one snapshot, by path. Never pools snapshots."""
    digest = inv.digest()
    expected = {i.key: i for i in inv.identities}
    seen: Counter[tuple[str, RunPath]] = Counter((r.identity, r.path) for r in rows)
    duplicates = sorted(f"{k} {p.value}" for (k, p), n in seen.items() if n > 1)
    require(not duplicates, f"duplicate rows: {duplicates[:5]}")
    unknown = sorted({k for k, _ in seen} - expected.keys())
    require(not unknown, f"rows for identities outside the inventory: {unknown[:5]}")
    missing = sorted(f"{k} {p.value}" for k in expected for p in RunPath if (k, p) not in seen)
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
        require(row.failing_request is None or row.failing_request in identity.requests
                or row.failing_request.startswith(MANDATORY),
                f"{row.identity}: failing request {row.failing_request} is neither a request nor mandatory")
    by_path = {}
    for path in RunPath:
        mine = [r for r in rows if r.path is path]
        outcomes = Counter(r.outcome.value for r in mine)
        require(sum(outcomes.values()) == len(expected), f"{path.value} totals do not reconcile")
        stages: dict[str, dict[str, float]] = {}
        for row in mine:
            for stage in row.stages:
                total = stages.setdefault(stage.name, {"wall": 0.0, "peak_bytes": 0, "runs": 0})
                total["wall"] = round(total["wall"] + stage.wall, 3)
                total["peak_bytes"] = max(total["peak_bytes"], stage.peak_bytes)
                total["runs"] += 1
        by_path[path.value] = {
            "outcomes": dict(sorted(outcomes.items())),
            "answers": dict(sorted(Counter(f"{r.outcome.value}:{r.verdict.value}" for r in mine if r.verdict).items())),
            "requests": dict(sorted(Counter(f"{k.split('[')[0]}:{v.value}" for r in mine
                                            for k, v in r.requests.items()).items())),
            "stages": stages}
    return {"snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": digest,
            "identities": len(expected), "request_total": sum(len(i.requests) for i in inv.identities),
            "paths": by_path}


def read_rows(path: Path) -> list[Row]:
    return [parse(json.loads(line)) for line in path.read_text().splitlines() if line.strip()]


def main(argv: list[str]) -> None:
    if argv[:1] == ["unrun"] and len(argv) == 3:
        inv = load(Path(argv[1]))
        out = Path(argv[2])
        require(not out.exists(), f"{out} exists")
        out.write_text("".join(json.dumps(r.to_json(), sort_keys=True) + "\n" for r in unrun(inv)))
        print(f"{len(inv.identities)} identities, {len(RunPath)} paths, unrun, for {inv.snapshot}")
    elif argv[:1] == ["aggregate"] and len(argv) == 4:
        result = aggregate(load(Path(argv[1])), read_rows(Path(argv[2])))
        write(Path(argv[3]), result)
        print(f"{result['snapshot']}: {result['identities']} identities, "
              + "; ".join(f"{p} {v['outcomes']}" for p, v in result["paths"].items()))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        sys.exit("needs Python 3.10 or later; set PYTHON")
    try:
        main(sys.argv[1:])
    except (RowError, InventoryError) as error:
        sys.exit(f"rows: {error}")
