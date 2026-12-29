"""Display validated opt-in observations without changing the raw measurement.

Use each validator with supplemental.check.read_packet and its own external
pins. When both flags are supplied, validate_join also checks across packets,
including historical collections.
"""
from dataclasses import dataclass, field
from pathlib import Path
import sys

# The frontend owns the top-level module named check. The flag producer also
# checks for optimized Python before any of the corpus modules are imported.
_ci = Path(__file__).resolve().parents[2]
_path = sys.path.copy()
try:
    sys.path[:0] = [str(_ci), str(_ci / "language_coverage")]
    from language_pairs.flag_profiles import check as profiles
    from inventory import require
    from scope_delta import compare
finally:
    sys.path[:] = _path

GUARD_ID = "flag.experimental-action-guards"
PATTERN_ID = "flag.experimental-predicate-patterns"


@dataclass(frozen=True)
class Observation:
    key: str
    pairs: list[tuple[dict, dict]]
    controls: list[dict] = field(default_factory=list)


def _validate(text: str, revision: str, tools: dict[str, str], expected: str) -> dict:
    require(text.endswith("\n") and text.count("\n") == 1 and "\r" not in text,
            "expected one LF-terminated flag packet")
    packet = profiles.validate_packet(text, revision, tools)
    require(packet["id"] == expected, f"expected {expected}")
    return packet


def validate_guard_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    return _validate(text, revision, tools, GUARD_ID)


def validate_pattern_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    return _validate(text, revision, tools, PATTERN_ID)


def validate_join(guard: dict, pattern: dict) -> None:
    """Check two independently validated packets, regardless of revision."""
    require(guard["id"] == GUARD_ID and pattern["id"] == PATTERN_ID, "swapped flag packets")
    require(guard["run"] != pattern["run"], "reused collection run")
    requests = {case["answer"][1]["result"]["receipt"]["request"]
                for packet in (guard, pattern) for case in packet["cases"].values()}
    require(len(requests) == 4, "reused request across flag profiles")


def _side(packet: dict, model: str) -> dict:
    case = packet["cases"][model]
    record = case["answer"][1]
    features = packet["features"]
    lowered = {build: packet["lowering"][build]["lowered"][model] for build in features}
    return compare.witness(case) | dict(profile=record["profile"], ordinary=case["stock"][1]["outcome"],
                                        receipt=record["result"]["receipt"], features=features, lowering=lowered)


def _observations(packet: dict, stem: str) -> list[Observation]:
    key = profiles.IDS[stem]
    require(packet["id"] == key, f"expected {key}")
    good, bad = profiles.models(stem)
    return [Observation(key, [(_side(packet, good), _side(packet, bad))], [packet["isolation"]])]


def guard_observations(packet: dict) -> list[Observation]:
    return _observations(packet, profiles.GUARD)


def pattern_observations(packet: dict) -> list[Observation]:
    return _observations(packet, profiles.PATTERN)
