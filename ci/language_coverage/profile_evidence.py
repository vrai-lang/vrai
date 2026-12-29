"""Offline display of opt-in profile controls. Never register these as matrix pairs."""
from hashlib import sha256
import sys

from expansion import PAIRS
from inventory import require

sys.path[:0] = [str(PAIRS / name) for name in ("first", "middle")]
try:
    import profile_controls
finally:
    del sys.path[:2]


# Catalog labels apply only after the entire diagnostic has been checked.
LABELS = {
    "explicit_path": "ExprKind.GenericPath",
    "inferred_call": "flag.experimental-generic-functions",
    "ghost": "flag.experimental-ghost-carriers",
}


def validate_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    """Supplemental reader contract. Never accept the unpinned legacy format here."""
    require(isinstance(revision, str), "missing revision")
    try:
        return profile_controls.validate_packet(text, tools, revision=revision)
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError) as error:
        raise ValueError("malformed profile evidence or invalid receipt") from error


def observations(raw: bytes, pins: dict, *, seen_runs: set[str]) -> dict:
    """Check independent pins and consume the run once in the caller's comparison."""
    require(isinstance(pins, dict) and pins.keys() == {"revision", "run", "sha256", "tools"},
            "expected revision, run, sha256 and tools")
    require(sha256(raw).hexdigest() == pins["sha256"], "wrong raw digest")
    packet = validate_packet(raw.decode("utf-8"), pins["revision"], pins["tools"])
    run = packet["run"]
    require(run == pins["run"], "wrong collection run")
    require(run not in seen_runs, "duplicate collection run")
    rows = {}
    for stem, label in LABELS.items():
        cases = {model: packet["cases"][model] for model in profile_controls.models(stem)}
        rows[label] = dict(evidence="opt-in only", cases=cases)
    seen_runs.add(run)
    return rows
