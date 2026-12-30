"""Opt-in expect.empty_init evidence (F0030). No matrix registration or credit.

The initializer audit explains a test match, never a state verdict. Verification
repeats the checks from the checkout, without passing saved answers to Spock.
"""
import argparse
import json
import math
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

COVERAGE = Path(__file__).resolve().parents[2]
sys.path[:0] = [str(COVERAGE), str(COVERAGE.parent / "language_pairs/last")]
from cases import BIN, DUMPS, FLAGS
from decl_evidence import PROFILE
from grade_controls import attempt, tool_digests
from grade_evidence import (ORDINARY, check_costs, exact, invalid_number,
                            selected_audit, target, unique)
from grades import EXPECT, GRADE
from inventory import require
from run import digest, invoke

ENTRY = str(EXPECT)
MODELS = ("empty_ok", "empty_bad")
SCOPE = dict(omitted=[["expect", 2]], constraints=[], pending=[])
COMMANDS = {
    "ordinary": ORDINARY,
    "ignored": [*ORDINARY, "--ignore-expect"],
    "raw": FLAGS,
    "graded": [*FLAGS, GRADE],
    "graded_first": [*FLAGS, GRADE],
    "raw_second": FLAGS,
}


def pins(revision: str) -> dict:
    require(re.fullmatch("[0-9a-f]{40}", revision) and revision != "0" * 40, "expected full revision")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], text=True).strip()
    require(head == revision, "revision does not match HEAD")
    subprocess.run(["git", "diff", "--quiet", "--no-ext-diff", "HEAD", "--"], check=True)
    return dict(revision=revision, tools=tool_digests(), profile=PROFILE, dumps=DUMPS,
                source=ENTRY, sha256=digest(ENTRY), imports={}, flags=COMMANDS)


def check_inputs() -> None:
    # Both parser profiles must see the same import-free fixture and inheritance.
    expected = {"base": (None, ["init", "next"]), "empty_ok": ("base", ["expect"]),
                "empty_bad": ("empty_ok", ["init"])}
    for dump in DUMPS:
        code, graph = invoke([dump, ENTRY])
        require(code == 0 and graph["entry"] == ENTRY
                and [f["path"] for f in graph["files"]] == [ENTRY], "source or import drift")
        models = [item["Model"] for item in graph["files"][0]["ast"]["items"] if "Model" in item]
        for name, shape in expected.items():
            model, = [m for m in models if m["name"]["text"] == name]
            base = model["base"]
            keys = [e["Set"]["key"]["text"] for e in model["entries"]]
            require((base and base["text"], keys) == shape and graph["lowered"][name] is None,
                    f"{name}: changed inheritance, setting order or lowering")


def audit_row(line: str, model: str) -> dict:
    row = attempt(line)
    scope_fields = {"constraints", "pending"} if row["route"] == "empty-init" else set()
    check_costs({k: v for k, v in row.items() if k not in scope_fields}, model)
    # Keep the ordered evidence and actual process counts, excluding variable
    # time, peak memory and diagnostic text from the repeatable comparison.
    for key in ("reason", "wall_s", "proof_cpu_s", "discovery_cpu_s"):
        row.pop(key, None)
    for stage in ("proposal", "replay", "audit"):
        row[stage] = dict(processes=row[stage]["processes"])
    return row


def run_check(source: str, model: str, flags: list[str], log: Path) -> dict:
    log.write_text("")
    command = [BIN, "check", source, "--model", model, *flags]
    proc = subprocess.run(command, capture_output=True, text=True,
                          env=dict(os.environ, SPOCK_SOURCE_COSTS=str(log)))
    require(proc.stdout, (command, proc.returncode, proc.stderr[:500]))
    answer = json.loads(proc.stdout, object_pairs_hook=unique, parse_constant=invalid_number)
    rows = [audit_row(line, model) for line in log.read_text().splitlines()]
    if "--json" in flags:
        seconds = answer.pop("seconds")
        require(type(seconds) in (int, float) and math.isfinite(seconds) and seconds >= 0,
                f"{model}: invalid duration")
    return dict(code=proc.returncode, answer=answer, attempts=rows)


def ordinary(model: str, call: dict, ignored: bool) -> None:
    empty = model == "empty_bad"
    code = (150 if empty else 0) if ignored else (0 if empty else 1)
    report = call["answer"]
    outcome = report["outcome"]
    if empty:
        require(isinstance(outcome["message"], str), "missing ordinary diagnostic")
        exact(outcome, dict(kind="error", cause="empty_init", message=outcome["message"],
                            location=outcome["location"]), "wrong ordinary cause")
    else:
        exact(outcome, {"kind": "ok"}, "expected ordinary success")
    counts = dict(generated=0, distinct=0, depth=0, distinct_by_depth=[]) if empty else dict(
        generated=3, distinct=2, depth=2, distinct_by_depth=[1, 2])
    expected = dict(spec=ENTRY, model=model, version=1, outcome=outcome, expected="empty_init",
                    expectation_matched=empty, passed=code == 0, trace=[], unchecked=[], **counts)
    evidence = {k: v for k, v in report.items() if k not in ("seen_set", "warnings")}
    exact([call["code"], call["attempts"], evidence],
          [code, [], expected], f"{model}: wrong ordinary report or exit")


def check_side(model: str, calls: dict) -> str:
    require(calls.keys() == COMMANDS.keys(), f"{model}: missing or unexpected checks")
    ordinary(model, calls["ordinary"], False)
    ordinary(model, calls["ignored"], True)
    empty = model == "empty_bad"
    raw, graded = calls["raw"], calls["graded"]
    exact(calls["raw_second"], raw, f"{model}: order changed raw evidence")
    exact(calls["graded_first"], graded, f"{model}: order changed grade evidence")
    require(isinstance(graded["answer"].get("test_grade"), dict), f"{model}: missing grade")
    request = graded["answer"]["test_grade"]["request"]
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request)
            and request != "0" * 64, f"{model}: invalid request")
    if empty:
        reason = raw["answer"]["result"]["reason"]
        require(isinstance(reason, str) and reason, "missing raw refusal")
        result = dict(status="unverified", reason=reason, scope=None)
        exact(raw["attempts"], [], "unexpected raw initializer proof")
        audit = dict(model=model, request=request, route="empty-init", status="graded",
                     statement="EmptyInitStatementV11.Claim", **SCOPE,
                     replay=dict(processes=1), audit=dict(processes=1), proposal=dict(processes=0))
        exact(graded["attempts"], [audit], "missing or wrong initializer audit")
    else:
        receipt = dict(statement="SourceStatementV11.Claim", request=request)
        result = dict(status="verified-projected", scope=SCOPE, engine="finite", semantics="v1.1",
                      receipt=receipt, omissions=[dict(setting=["expect", 2],
                                                      reason={"test-expectation": "empty_init"})])
        exact(graded["attempts"], raw["attempts"], "grade changed state proof")
        rows = raw["attempts"]
        require([a["route"] for a in rows] in (["whole"], ["proposed", "whole"]),
                "missing final state audit")
        selected_audit("raw", rows, graded["answer"])

    code = 15 if empty else 0
    answer = dict(model=model, experimental=True, unsigned=True, profile=PROFILE, result=result)
    grade = dict(position=2, expected=target("empty_init"), actual=target("empty_init" if empty else "ok"),
                 matched=empty, setting=None, occurrence=None)
    proof = dict(statement="GradeStatementV11.Claim", request=request, slot=None, grade=grade)
    exact([raw["code"], raw["answer"], graded["code"], graded["answer"]],
          [code, answer, code, dict(answer, test_grade=proof)], f"{model}: wrong verdict or grade")
    return request


def collect(revision: str) -> dict:
    inputs = pins(revision)
    check_inputs()
    sides = {}
    requests = set()
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        for model in MODELS:
            calls = {label: run_check(ENTRY, model, flags, log) for label, flags in COMMANDS.items()}
            request = check_side(model, calls)
            require(request not in requests, "duplicate request")
            requests.add(request)
            sides[model] = calls
            print(model, request, "ordinary", calls["ordinary"]["code"], "ignored", calls["ignored"]["code"],
                  "f0", calls["raw"]["code"], "both orders checked", file=sys.stderr, flush=True)
    exact(pins(revision), inputs, "source, revision or tool drift")
    return dict(diagnostic="expect.empty_init", **inputs, sides=sides)


def verify(text: str, fresh: dict) -> None:
    # Even a consistent rewrite of every receipt and log must match a fresh
    # request. Never use the packet to choose inputs, tools, models or flags.
    saved = json.loads(text, object_pairs_hook=unique, parse_float=invalid_number, parse_constant=invalid_number)
    exact(saved, fresh, "expect.empty_init evidence differs from fresh checks")


def main() -> None:
    parser = argparse.ArgumentParser(description="Collect or recheck experimental empty initializer grades")
    parser.add_argument("revision")
    parser.add_argument("--verify", type=Path)
    args = parser.parse_args()
    saved = args.verify.read_text() if args.verify else None
    packet = collect(args.revision)
    if saved is None:
        print(json.dumps(packet, separators=(",", ":"), allow_nan=False))
    else:
        verify(saved, packet)
        print("Verified expect.empty_init against fresh results at", args.revision)


if __name__ == "__main__":
    main()
