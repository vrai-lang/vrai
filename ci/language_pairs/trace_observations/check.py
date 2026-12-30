"""Experimental trace diagnostics. The source-only receipt covers the invariant alone."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory
from typing import NamedTuple
import uuid

from cases import BIN, FLAGS
from inventory import require
from middle.receipt_checks import proof_routes
from probe_attempts import check_attempts
from run import digest
from validate import CORPUS, same_json

FIRST = "ci/language_pairs/first"
SOURCE = f"{FIRST}/component.spock"
SOURCE_SHA = "4cd8e9f111dfc85340eaf26d18f533bcf82c852a9911f92635bbc37c6863a732"
MODEL = "component_ok"
ORDINARY = ["--json", "--no-cache"]


class Observation(NamedTuple):
    feature: str
    text: bytes
    difference: tuple[str, int, int] | None = None


# Independent expectations for the existing files. Never pass these to either checker.
TRACES = {
    "hole_ok": Observation("ExprKind.Hole", b"0 n = (_, 0)\n1 n = (_, 1)\n"),
    "hole_bad": Observation("ExprKind.Hole", b"0 n = (_, 0)\n1 n = (4, _)\n", ("n.0", 4, 3)),
    "component_ok": Observation("PathStep.Component", b"0 n.1 = 0\n1 n.1 = 1\n"),
    "component_bad": Observation("PathStep.Component", b"0 n.1 = 0\n1 n.1 = 2\n", ("n.1", 2, 1)),
}


def call(command: list[str], root: Path = Path("."), log: Path | None = None) -> dict:
    files = {path: digest(root / path) for path in command[2:command.index("--model")]}
    env = os.environ.copy()
    if log is not None:
        env["SPOCK_SOURCE_COSTS"] = str(log)
    proc = subprocess.run([Path(command[0]).resolve(), *command[1:]], cwd=root, env=env,
                          stdin=subprocess.DEVNULL, capture_output=True)
    if proc.stderr:
        # Cold source checks can link a Lean writer. Keep its diagnostics off packet stdout.
        print(command, proc.returncode, repr(proc.stderr), file=sys.stderr)
        require(log is not None, "unexpected ordinary CLI diagnostic")
    require(files == {path: digest(root / path) for path in files}, "input changed during check")
    return dict(command=command, files=files, exit=proc.returncode, report=CORPUS["decode_record"](proc.stdout))


def observe(name: str, root: Path = Path(".")) -> dict:
    trace = f"{FIRST}/{name}.trace"
    reply = call([BIN, "trace", SOURCE, trace, "--model", MODEL, "--json"], root)
    return dict(feature=TRACES[name].feature, **reply)


def source_only() -> dict:
    command = [BIN, "check", SOURCE, "--model", MODEL]
    ordinary = call(command + ORDINARY)
    with TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        certificate = call(command + FLAGS, log=log)
        attempts = [CORPUS["decode_record"](line) for line in log.read_bytes().splitlines()]
    return dict(ordinary=ordinary, certificate=certificate, attempts=attempts)


def elapsed(report: dict) -> float | int:
    seconds = report.get("seconds")
    require(type(seconds) in (int, float) and seconds >= 0, "invalid elapsed time")
    return seconds


def validate_trace(name: str, case: dict) -> None:
    expected = TRACES[name]
    trace = f"{FIRST}/{name}.trace"
    require(case.get("feature") == expected.feature and
            case.get("command") == [BIN, "trace", SOURCE, trace, "--model", MODEL, "--json"],
            f"{name}: wrong trace invocation")
    require(Path(trace).read_bytes() == expected.text and
            case.get("files") == {SOURCE: SOURCE_SHA, trace: sha256(expected.text).hexdigest()},
            f"{name}: wrong trace or source bytes")

    initial = dict(action=None, args=[], state=dict(n=[3, 0]))
    toggle = dict(action="State::toggle", args=[], state=dict(n=[3, 1]))
    behavior = [dict(line=1, **initial)]
    actions = ["State::toggle"]
    if expected.difference is None:
        behavior.append(dict(line=2, **toggle))
        outcome = dict(kind="matches")
        code = 0
    else:
        path, seen, spec = expected.difference
        why = dict(kind="differs", step=toggle, differences=[dict(path=path, seen=seen, spec=spec)])
        outcome = dict(kind="diverges", line=2, misses=[{"from": initial, "why": why}])
        code = 14
    coverage = dict(actions=[] if code else actions, leaf_actions=actions, missing_actions=actions if code else [],
                    observed_fields=["n"], spec_fields=["n"], missing_fields=[], stutters=0)
    report = dict(version=3, mode="trace", search="breadth_first", spec=SOURCE, model=MODEL, trace=trace,
                  outcome=outcome, unchecked=[], states=2, matched=len(behavior), most=1, generated=2,
                  seconds=elapsed(case["report"]), behavior=behavior, coverage=coverage)
    require(case.keys() == {"feature", "command", "files", "exit", "report"} and
            same_json([case["exit"], case["report"]], [code, report]), f"{name}: wrong trace result")


def validate_source(source: dict) -> None:
    require(source.keys() == {"ordinary", "certificate", "attempts"}, "wrong source controls")
    for key, flags in (("ordinary", ORDINARY), ("certificate", FLAGS)):
        command = [BIN, "check", SOURCE, "--model", MODEL, *flags]
        require(same_json(source[key], dict(command=command, files={SOURCE: SOURCE_SHA}, exit=0,
                                            report=source[key]["report"])), "wrong source-only invocation")
    ordinary = source["ordinary"]["report"]
    expected = dict(version=1, spec=SOURCE, model=MODEL, expected="ok", outcome=dict(kind="ok"),
                    passed=True, expectation_matched=True, unchecked=[], trace=[], warnings=[],
                    depth=2, distinct=2, distinct_by_depth=[1, 2], generated=3, seen_set="plain",
                    seconds=elapsed(ordinary))
    require(same_json(ordinary, expected), "wrong invariant check")

    record = source["certificate"]["report"]
    result = record["result"]
    check_attempts(source["attempts"], MODEL, result)
    CORPUS["shaped"](result)
    request = CORPUS["statement"](result, "SourceStatementV11.Claim")
    require(isinstance(request, str) and request != "0" * 64, "missing source request")
    receipt = dict(request=request, statement="SourceStatementV11.Claim")
    # The driver can prove safety by induction before trying the finite closure.
    # This model declares no inductive argument, so any such proof uses a proposal.
    if result["engine"] == "induction":
        receipt["invariants"] = "proposed"
    invariant = dict(status="verified-full", engine=result["engine"], semantics="v1.1", receipt=receipt)
    require(same_json(record, dict(model=MODEL, experimental=True, unsigned=True, profile=CORPUS["PROFILE"],
                                   result=invariant)), "wrong invariant receipt")
    final = source["attempts"][-1]
    require(final["route"] in proof_routes(result) and final["reason"] == "-" and "omitted" not in final,
            "wrong invariant route")


def validate_packet(raw: bytes, run: str, binary: str, checksum: str) -> dict:
    """Use the run, binary and complete packet digest retained separately at collection."""
    packet = CORPUS["decode_record"](raw)
    require(packet.keys() == {"diagnostic", "run", "binary", "observations", "source_only"} and
            packet["diagnostic"] == "trace-observations", "wrong diagnostic")
    require(re.fullmatch("[0-9a-f]{32}", run) and re.fullmatch("[0-9a-f]{64}", binary)
            and run != "0" * 32 and binary != "0" * 64 and packet["run"] == run
            and packet["binary"] == binary, "stale run or binary")
    require(digest(SOURCE) == SOURCE_SHA, "changed component source")
    observations = packet["observations"]
    require(observations.keys() == TRACES.keys(), "wrong observation set")
    for name in TRACES:
        validate_trace(name, observations[name])
    validate_source(packet["source_only"])
    require(sha256(raw).hexdigest() == checksum, "changed packet")
    return packet


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--pins", type=Path, help="also save the run ID, binary SHA-256 and packet SHA-256")
    mode.add_argument("--validate", nargs=4, metavar=("PACKET", "RUN", "BINARY_SHA256", "PACKET_SHA256"))
    args = parser.parse_args()
    if args.validate:
        path, run, binary, checksum = args.validate
        validate_packet(Path(path).read_bytes(), run, binary, checksum)
        return

    run, binary = uuid.uuid4().hex, digest(BIN)
    packet = dict(diagnostic="trace-observations", run=run, binary=binary,
                  observations={name: observe(name) for name in TRACES}, source_only=source_only())
    raw = (json.dumps(packet, sort_keys=True, separators=(",", ":"), allow_nan=False) + "\n").encode()
    checksum = sha256(raw).hexdigest()
    require(digest(BIN) == binary, "changed binary")
    try:
        validate_packet(raw, run, binary, checksum)
    except Exception:
        print("rejected trace diagnostic", raw.decode(), file=sys.stderr)
        raise
    print("trace-observations pins", run, binary, checksum, file=sys.stderr)
    if args.pins:
        with args.pins.open("x") as pins:
            print(run, binary, checksum, file=pins)
    sys.stdout.buffer.write(raw)


if __name__ == "__main__":
    main()
