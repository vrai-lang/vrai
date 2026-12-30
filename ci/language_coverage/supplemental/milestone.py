"""Experimental companion to a complete hosted language diagnostic.

Supply the checkout SHA and Actions run ID independently. Each optional PACKET
needs its own PINS file (revision, run, sha256 and tools). Only producer-validated
observations from this revision appear beside raw witnesses. Nothing here
registers an exercise, changes a raw outcome or grants coverage credit.
"""
import argparse
from collections.abc import Callable, Iterable
from dataclasses import dataclass, field
from hashlib import sha256
from importlib import import_module
import json
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from supplemental import check
from scope_delta import compare
import grade_evidence
import profile_evidence
from inventory import require
from validate import unique


def details(case: dict) -> dict:
    record = case["answer"][1]
    result = record["result"]
    default, gate = case["lowered"]
    return dict(profile=record["profile"], lowering=dict(default=default, gate=gate),
                ordinary=case["stock"][1]["outcome"],
                **{k: result[k] for k in ("trace", "projected_rank") if k in result})


def measurement(artifact: Path, revision: str, runner: str) -> dict:
    report = compare.compare(artifact, revision, runner)
    # The comparator omits profiles and tool hashes. Read only the exact bytes
    # it validated, including its full-selection and candidate controls.
    raw = (artifact / "raw.json").read_bytes()
    require(sha256(raw).hexdigest() == report["sha256"], "raw changed after validation")
    data = json.loads(raw, object_pairs_hook=unique)
    rows = report["rows"]
    for key, pair in data["cases"].items():
        for side, case in zip(rows[key]["pair"], pair, strict=True):
            side.update(details(case))
    # Replace the comparator's unavailable group placeholders with per-ID evidence.
    del report["auxiliary"]
    return dict(report, tools=data["tools"], raw_selected=len(data["cases"]),
                raw_totals=compare.subtotal(list(rows.values())))


@dataclass(frozen=True)
class Observation:
    key: str
    pairs: list[tuple[dict, dict]]
    controls: list[dict] = field(default_factory=list)


@dataclass(frozen=True)
class Producer:
    """A trusted validator and display adapter. Never load a pre-scored row file."""
    validate: check.PacketValidator
    duty: str
    evidence: str
    observations: Callable[[dict], Iterable[Observation]]


def witness(case: dict) -> dict:
    # Match settings.report even when only one settings collection is supplied.
    require(case["stock"][1].keys() <= {"outcome", "unchecked", "trace", "back_to"},
            "unexpected ordinary field")
    return compare.witness(case) | details(case)


def declarations(packet: dict) -> Iterable[Observation]:
    cases = packet["cases"]
    for name in packet["groups"]:
        pairs = [(witness(cases[good]), witness(cases[bad]))
                 for setting, good, bad in check.trace_controls.PAIRS if setting == name]
        ordered = [witness(cases[model])
                   for setting, model in check.trace_controls.ORDERED if setting == name]
        yield Observation("setting." + name, pairs, ordered)


def rankings(packet: dict) -> Iterable[Observation]:
    cases = packet["cases"]
    yield Observation("setting.rankings", [(witness(cases["decreasing"]), witness(cases["constant_rank"]))])


GRADE_LABELS = {
    "success": "expect.ok", "live": "expect.deadlock", "invariant": "expect.invariant",
    "step": "expect.step_property", "property": "expect.property",
}


def grade_witness(pair: dict, side: str) -> dict:
    case = pair[side]
    raw = case["raw"]
    result = raw["result"]
    # The selected whole proof can precede a later proposal. Keep both selected
    # audits from the validator, along with the actual raw result and grade.
    return dict(entry=pair["source"], side=side, model=raw["model"], profile=raw["profile"],
                request=result["receipt"]["request"], engine=result["engine"], verdict=result["status"],
                scope=result["scope"], result=result, ordinary=case["ordinary"]["outcome"],
                **{k: case[k] for k in ("ordinary_exit", "raw_exit", "graded_exit",
                                       "raw_attempt", "attempt", "test_grade")})


def grades(packet: dict) -> Iterable[Observation]:
    # Order by model side. For every duty except expect.ok, the bad side matches.
    for stem, key in GRADE_LABELS.items():
        pair = packet["pairs"][stem]
        yield Observation(key, [(grade_witness(pair, "ok"), grade_witness(pair, "bad"))])


def profiles(packet: dict) -> Iterable[Observation]:
    cases = packet["cases"]
    for stem, key in profile_evidence.LABELS.items():
        good, bad = profile_evidence.profile_controls.models(stem)
        yield Observation(key, [(witness(cases[good]), witness(cases[bad]))])


PRODUCERS = {
    "trace": Producer(check.trace_controls.validate_packet, "declaration", "declaration only", declarations),
    "rank": Producer(check.rank_controls.validate_packet, "projected_ranking", "projected ranking only", rankings),
    "grade": Producer(grade_evidence.validate_packet, "grade", "grade only", grades),
    "profile": Producer(profile_evidence.validate_packet, "semantic", "opt-in only", profiles),
}
FLAG_IDS = {"guard": "flag.experimental-action-guards", "pattern": "flag.experimental-predicate-patterns"}


def producer_for(kind: str) -> Producer:
    if kind in PRODUCERS:
        return PRODUCERS[kind]
    require(kind in FLAG_IDS, f"unknown collection {kind}")
    try:
        adapter = import_module("supplemental.flag_adapter")
    except ImportError as error:
        raise ValueError(f"--{kind} requires supplemental.flag_adapter: {error}") from error
    if kind == "guard":
        return Producer(adapter.validate_guard_packet, "semantic", "opt-in only", adapter.guard_observations)
    return Producer(adapter.validate_pattern_packet, "semantic", "opt-in only", adapter.pattern_observations)


def report(artifact: Path, revision: str, runner: str, packets: dict[str, tuple[Path, Path]]) -> dict:
    result = measurement(artifact, revision, runner)
    rows = result["rows"]
    for row in rows.values():
        row["supplemental"] = dict(evidence="unavailable")
    current, historical = {}, {}
    runs = {result["run"]}
    requests = {side["request"] for row in rows.values() for side in row["pair"] if side["request"] is not None}
    flag_requests = set()
    seen = set()
    pending = {}
    for kind, paths in packets.items():
        producer = producer_for(kind)
        packet, pins = check.read_packet(*paths, producer.validate)
        require(pins["run"] not in runs, "reused collection run")
        runs.add(pins["run"])
        if kind in FLAG_IDS:
            # Each validator sees just one pair. The two exports must also be
            # independent when joined, even if one revision is historical.
            require(packet["id"] == FLAG_IDS[kind], f"wrong --{kind} extension")
            for case in packet["cases"].values():
                request = case["answer"][1]["result"]["receipt"]["request"]
                require(request not in flag_requests, "reused request across flag profiles")
                flag_requests.add(request)
        same_revision = pins["revision"] == revision
        ids = []
        for observation in producer.observations(packet):
            key = observation.key
            if kind in FLAG_IDS:
                require(key == packet["id"], f"wrong --{kind} observation")
            require(key in rows and rows[key]["duty"] == producer.duty, f"unexpected supplemental ID {key}")
            require(key not in seen, f"duplicate supplemental ID {key}")
            require(observation.pairs and all(len(pair) == 2 for pair in observation.pairs),
                    f"incomplete supplemental pair for {key}")
            seen.add(key)
            ids.append(key)
            if same_revision:
                # Count each displayed side once, even when raw and graded audits
                # share its request. Only trace controls carry audited requests.
                sides = [side for pair in observation.pairs for side in pair]
                if kind == "trace":
                    sides.extend(observation.controls)
                for side in sides:
                    request = side["request"]
                    require(request not in requests, f"reused request for {key}")
                    requests.add(request)
                rows[key]["supplemental"] = dict(producer=kind, evidence=producer.evidence,
                                                  pairs=observation.pairs, controls=observation.controls)
                if rows[key]["raw"] == "untested":
                    pending[key] = producer.evidence
        require(ids, "empty supplemental collection")
        records = current if same_revision else historical
        records[kind] = dict(recorded=pins, ids=sorted(ids))
    return dict(result, current=current, historical=historical,
                pending_registrations=dict(owner="#1829", candidates=pending))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__, allow_abbrev=False)
    parser.add_argument("artifact", type=Path)
    parser.add_argument("revision")
    parser.add_argument("runner")
    kinds = (*PRODUCERS, *FLAG_IDS)
    for kind in kinds:
        parser.add_argument("--" + kind, type=Path, nargs=2, metavar=("PACKET", "PINS"),
                            action="append", default=[])
    args = parser.parse_args()
    packets = {}
    for kind in kinds:
        paths = getattr(args, kind)
        if len(paths) > 1:
            parser.error(f"duplicate --{kind}")
        if paths:
            packets[kind] = tuple(paths[0])
    try:
        result = report(args.artifact, args.revision, args.runner, packets)
        output = json.dumps(result, indent=2, allow_nan=False, ensure_ascii=False)
    except (OSError, ValueError) as error:
        parser.error(f"invalid milestone evidence: {error}")
    except (KeyError, TypeError, IndexError, AttributeError, AssertionError):
        parser.error("malformed milestone evidence or invalid receipt")
    print(output)


if __name__ == "__main__":
    main()
