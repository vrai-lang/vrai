"""Experimental offline diagnostic for independently recorded trace and ranking packets.

Each PINS file is a separate JSON object with revision (full commit), run (collection
ID), sha256 (exact packet bytes) and tools (tool name to SHA-256). Supply these from
independent records. The validators check fixtures against the current checkout.
They do not rebuild the recorded tools or establish a common measurement revision.
"""
import argparse
from collections.abc import Callable
from hashlib import sha256
import json
from pathlib import Path
import sys

# trace_controls imports the frontend's check.py. Put it ahead of this script.
ROOT = Path(__file__).resolve().parents[3]
sys.path[:0] = [str(ROOT / path) for path in (
    "ci/language_pairs/last", "ci/language_coverage", "formal/experimental/f0/frontend/cli")]
import rank_controls
import trace_controls
from inventory import require
from validate import unique

PacketValidator = Callable[[str, str, dict[str, str]], dict]


def read_packet(path: Path, pins_path: Path,
                validate: PacketValidator) -> tuple[dict, dict]:
    """Bind the producer's validated export to a separate collection record."""
    pins = json.loads(pins_path.read_bytes(), object_pairs_hook=unique)
    require(isinstance(pins, dict) and pins.keys() == {"revision", "run", "sha256", "tools"},
            "expected revision, run, sha256 and tools")
    raw = path.read_bytes()
    require(sha256(raw).hexdigest() == pins["sha256"], "wrong raw digest")
    packet = validate(raw.decode("utf-8"), pins["revision"], pins["tools"])
    require(packet["revision"] == pins["revision"], "wrong collection revision")
    require(packet["run"] == pins["run"], "wrong collection run")
    require(packet["tools"] == pins["tools"], "wrong tool digests")
    return packet, pins


def report(trace: list[Path] | None, rank: list[Path] | None) -> dict:
    def check_ordinary_fields(packet: dict) -> None:
        # Match the fields retained by trace_controls.accepted and run.collect.
        for case in packet["cases"].values():
            require(case["stock"][1].keys() <= {"outcome", "unchecked", "trace", "back_to"},
                    "unexpected ordinary field")

    auxiliary = {name: dict(evidence="unavailable")
                 for name in ("declaration", "projected_ranking", "grade")}
    if trace:
        packet, pins = read_packet(*trace, trace_controls.validate_packet)
        check_ordinary_fields(packet)
        auxiliary["declaration"] = dict(evidence="declaration only", recorded=pins, groups=packet["groups"])
    if rank:
        packet, pins = read_packet(*rank, rank_controls.validate_packet)
        check_ordinary_fields(packet)
        cases = {}
        for name, case in packet["cases"].items():
            result = case["answer"][1]["result"]
            cases[name] = dict(ordinary=case["stock"][1]["outcome"], status=result["status"],
                               projected_rank=result["projected_rank"], scope=result["scope"])
        auxiliary["projected_ranking"] = dict(evidence="projected ranking only", recorded=pins, cases=cases)
    return dict(diagnostic=True, auxiliary=auxiliary)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    for kind in ("trace", "rank"):
        parser.add_argument("--" + kind, type=Path, nargs=2, metavar=("PACKET", "PINS"),
                            action="append", default=[])
    args = parser.parse_args()
    if not (args.trace or args.rank) or len(args.trace) > 1 or len(args.rank) > 1:
        parser.error("supply --trace, --rank or both, at most once each")
    try:
        output = report(args.trace[0] if args.trace else None, args.rank[0] if args.rank else None)
    except (OSError, ValueError) as error:
        parser.error(f"invalid supplemental evidence: {error}")
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError):
        # Corpus assertion payloads can contain the entire answer.
        parser.error("malformed supplemental evidence or invalid receipt")
    print(json.dumps(output, indent=2, allow_nan=False))
