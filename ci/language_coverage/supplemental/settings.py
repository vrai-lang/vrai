"""Experimental settings diagnostic for one independently specified checkout SHA.

Supply both original exports and their separate PINS files (revision, run,
sha256 of the exact stdout bytes, tools mapping executable names to SHA-256).
Pass the same four files directly to the milestone diagnostic. Registration
describes the checkout. No coverage totals change.

Trace evidence binds declarations only. Decoder execution and trace
conformance require replay. A failed projected decrease leaves the
ordinary eventuality intact.
"""
import argparse
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from supplemental import check
from inventory import require
from validate import ALL


def declaration(case: dict) -> dict:
    result = case["answer"][1]["result"]
    return dict(request=result["receipt"]["request"], safety=result["status"], trace=result["trace"])


def ranking(case: dict) -> dict:
    result = case["answer"][1]["result"]
    return dict(ordinary=case["stock"][1]["outcome"], status=result["status"],
                projected_rank=result["projected_rank"], scope=result["scope"])


def report(revision: str, trace: tuple[Path, Path], rank: tuple[Path, Path]) -> dict:
    declarations, trace_pins = check.read_packet(*trace, check.trace_controls.validate_packet)
    rankings, rank_pins = check.read_packet(*rank, check.rank_controls.validate_packet)
    require(trace_pins["revision"] == rank_pins["revision"] == revision,
            "both collections must match the requested revision")
    require(trace_pins["run"] != rank_pins["run"], "reused collection run")

    # The producers validate the values. Reject extra ordinary fields that
    # neither collector exports, including claims outside the checked scope.
    seen_requests: set[str] = set()
    for packet in (declarations, rankings):
        for case in packet["cases"].values():
            require(case["stock"][1].keys() <= {"outcome", "unchecked", "trace", "back_to"},
                    "unexpected ordinary field")
            # Attempts and projected copies are already bound to this case's receipt.
            request = case["answer"][1]["result"]["receipt"]["request"]
            require(request not in seen_requests, "reused request across settings collections")
            seen_requests.add(request)

    rows = {}
    for name, group in declarations["groups"].items():
        key = "setting." + name
        rows[key] = dict(producer="trace", evidence=group["evidence"], registered=key in ALL,
                         cases={model: declaration(declarations["cases"][model]) for model in group["requests"]})
    rows["setting.rankings"] = dict(producer="rank", evidence="projected ranking only",
                                    registered="setting.rankings" in ALL,
                                    cases={model: ranking(case) for model, case in rankings["cases"].items()})
    return dict(diagnostic=True, revision=revision, recorded=dict(trace=trace_pins, rank=rank_pins), rows=rows)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("revision", help="expected full commit SHA for both exports")
    for kind in ("trace", "rank"):
        parser.add_argument("--" + kind, type=Path, nargs=2, metavar=("PACKET", "PINS"),
                            action="append", required=True)
    args = parser.parse_args()
    if len(args.trace) != 1 or len(args.rank) != 1:
        parser.error("supply --trace and --rank exactly once each")
    try:
        output = report(args.revision, tuple(args.trace[0]), tuple(args.rank[0]))
        text = json.dumps(output, indent=2, allow_nan=False)
    except (OSError, ValueError) as error:
        parser.error(f"invalid settings evidence: {error}")
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError, RecursionError):
        parser.error("malformed settings evidence or invalid receipt")
    print(text)


if __name__ == "__main__":
    main()
