"""Offline, experimental grade-pair checks. No proof search or coverage credit.

Check the raw file hash and run ID separately (supplemental.check.read_packet).
The collector and the importer use the same selection rules, including under -OO.
"""
from collections.abc import Iterator
from itertools import pairwise, zip_longest
import json
from pathlib import Path
import re
import sys

import grades
from cases import BIN, DUMPS, FLAGS
from decl_evidence import PROFILE
from expansion import files
from inventory import require
from run import digest

ORDINARY = ["--json", "--no-cache"]
# These expectations are checked after the calls. Only source and model vary.
INVARIANT = "invariant(State::small)"
STEP = "step_property(State::unit)"
PROPERTY = "property(State::bounded)"
PAIRS = {
    "success": (grades.EXPECT, "ok", INVARIANT),
    "live": (grades.DEADLOCK, "deadlock", "deadlock"),
    "invariant": (grades.EXPECT, INVARIANT, INVARIANT),
    "step": (grades.EXPECT, STEP, STEP),
    "property": (grades.EXPECT, PROPERTY, PROPERTY),
}


def unique(pairs: list[tuple[str, object]]) -> dict:
    # validate.unique imports the corpus judge, which refuses optimized Python.
    obj = dict(pairs)
    require(len(obj) == len(pairs), "duplicate grade evidence key")
    return obj


def invalid_number(token: str) -> None:
    raise ValueError(f"unexpected non-integer in grade evidence: {token[:40]}")


MISSING = object()


def differences(actual: object, expected: object, path: str = "$") -> Iterator[str]:
    """Report every differing JSON field, distinguishing absent, null and false."""
    if isinstance(actual, dict) and isinstance(expected, dict):
        for key in sorted(actual.keys() | expected.keys()):
            field = f".{key}" if key.isidentifier() else f"[{json.dumps(key)}]"
            yield from differences(actual.get(key, MISSING), expected.get(key, MISSING), path + field)
    elif isinstance(actual, list) and isinstance(expected, list):
        for i, (got, want) in enumerate(zip_longest(actual, expected, fillvalue=MISSING)):
            yield from differences(got, want, f"{path}[{i}]")
    elif type(actual) is not type(expected) or actual != expected:
        want = "<missing>" if expected is MISSING else json.dumps(expected, sort_keys=True)
        got = "<missing>" if actual is MISSING else json.dumps(actual, sort_keys=True)
        yield f"{path} expected {want}, got {got}"


def exact(actual: object, expected: object, message: str) -> None:
    # Equality of nested Python containers alone accepts false for slot 0.
    if json.dumps(actual, sort_keys=True) != json.dumps(expected, sort_keys=True):
        raise ValueError("\n".join([message, *differences(actual, expected)]))


def brief(value: object) -> str:
    """Keep each log field on one line, even for malformed CLI output."""
    if value is MISSING:
        return "<missing>"
    if isinstance(value, (dict, list)):
        return f"<{type(value).__name__}>"
    text = ascii(value[:81] if isinstance(value, str) else value)
    return text if len(text) <= 80 else text[:77] + "..."


def processes(attempt: dict, stage: str) -> object:
    cost = attempt.get(stage)
    return cost.get("processes", MISSING) if isinstance(cost, dict) else MISSING


def audit_errors(attempt: dict, statement: str, status: str) -> list[str]:
    errors = []
    for key, expected in [("statement", statement), ("status", status)]:
        actual = attempt.get(key, MISSING)
        if type(actual) is not type(expected) or actual != expected:
            detail = f"{key} expected {brief(expected)}, got {brief(actual)}"
            if actual is not MISSING and type(actual) is not type(expected):
                detail += f" ({type(actual).__name__} vs {type(expected).__name__})"
            errors.append(detail)
    for stage in ("replay", "audit"):
        count = processes(attempt, stage)
        if type(count) is not int or count <= 0:
            actual = brief(count) if count is MISSING else f"{brief(count)} ({type(count).__name__})"
            errors.append(f"{stage}.processes expected positive int, got {actual}")
    return errors


def property_projection(omitted: object) -> bool:
    # In stronger(), equal-strength induction wins only for a strict subset.
    # Omitting the property rules that out when the whole proof omits only expect.
    if not isinstance(omitted, list) or not 1 <= len(omitted) <= 2:
        return False
    for item in omitted:
        if not isinstance(item, list) or len(item) != 2 or type(item[1]) is not int:
            return False
    return omitted.count(["properties", 2]) == 1 and omitted.count(["expect", 3]) == len(omitted) - 1


def selected_audit(call: str, attempts: list[dict], record: dict) -> dict:
    model, result = record["model"], record["result"]
    receipt = result["receipt"]
    request = receipt["request"]
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request)
            and isinstance(attempts, list) and attempts
            and all(isinstance(a, dict) and a.get("model") == model and a.get("request") == request
                    for a in attempts), (model, call, "missing attempts or wrong grade request"))
    errors = []
    projected = "verified-projected"
    if len(attempts) == 2 and all(a.get("status") == projected for a in attempts):
        if receipt["statement"] == "TemporalStatementV11.Claim":
            selected, proposal = attempts
            proposal_statement = "SourceStatementV11.Claim"
            if (model != "property_ok" or result.get("engine") != "finite"
                    or record["test_grade"]["grade"]["expected"]["kind"] != "property"):
                errors.append("expected the finite property_ok proof")
            if not property_projection(proposal.get("omitted")):
                errors.append("proposed omitted must include properties at 2")
        else:
            # A safe result has actual kind "ok". The expected duty determines the claim.
            proposal, selected = attempts
            step = record["test_grade"]["grade"]["expected"]["kind"] == "step_property"
            proposal_statement = "StepStatementV11.Claim" if step else "SourceStatementV11.Claim"
            if receipt["statement"] != proposal_statement or result.get("engine") != "finite":
                errors.append(f"expected finite {proposal_statement} confirmation, "
                              f"got engine={brief(result.get('engine', MISSING))} "
                              f"statement={brief(receipt['statement'])}")
            if json.dumps(proposal.get("omitted")) != json.dumps(result["scope"]["omitted"]):
                errors.append("proposed omitted must match receipt scope")
        if selected.get("route") != "whole" or proposal.get("route") != "proposed":
            errors.append("wrong whole and proposed route order for receipt")
        errors.extend("proposed " + e for e in audit_errors(proposal, proposal_statement, projected))
    else:
        selected = attempts[-1]
        if len(attempts) > 2:
            errors.append("too many attempts")
        if any(a.get("status") != "unverified" or a.get("statement") != "-"
               or "omitted" in a for a in attempts[:-1]):
            errors.append("unexpected prior verdict")
    if result["status"] == projected:
        # Both calls can log the same wrong omission, even after a timeout.
        scope = dict(omitted=selected.get("omitted"), constraints=[], pending=[])
        if json.dumps(scope, sort_keys=True) != json.dumps(result["scope"], sort_keys=True):
            errors.append("selected omitted must match receipt scope")
    elif "omitted" in selected:
        errors.append("unexpected omissions in a refutation log")
    errors.extend(audit_errors(selected, receipt["statement"], result["status"]))
    if not errors:
        return selected

    start = max(0, len(attempts) - 6)
    lines = [f"{model} final audit failed ({call}): " + "; ".join(errors),
             f"attempts {start + 1}..{len(attempts)} of {len(attempts)}"]
    for i, attempt in enumerate(attempts[start:], start + 1):
        fields = [f"{key}={brief(attempt.get(key, MISSING))}"
                  for key in ("route", "status", "statement", "reason")]
        fields.extend(f"{key}={brief(processes(attempt, key))}" for key in ("replay", "audit"))
        if len(attempts) == 2 and "omitted" in attempt:
            fields.append(f"omitted={brief(json.dumps(attempt['omitted']))}")
        lines.append(f"#{i} " + " ".join(fields))
    message = "\n".join(lines)
    print(message, file=sys.stderr)
    raise ValueError(message)


def semantics(attempts: list[dict]) -> str:
    # Costs may vary and reason is diagnostic text. Compare ordered, typed evidence.
    fields = ("model", "request", "route", "status", "statement", "omitted")
    return json.dumps([{k: a[k] for k in fields if k in a} for a in attempts], sort_keys=True)


def target(label: str) -> dict:
    kind, _, name = label.partition("(")
    return dict(kind=kind, name=name.removesuffix(")") or None)


def measurement(value: object) -> bool:
    # Only diagnostic costs can be decimal strings, never evidence counts.
    return grades.natural(value) or (isinstance(value, str)
                                     and re.fullmatch(r"[0-9]+(?:\.[0-9]+)?(?:e[+-]?[0-9]+)?", value) is not None)


def check_costs(row: dict, model: str) -> None:
    times = {"wall_s", "proof_cpu_s", "discovery_cpu_s"}
    fields = {"model", "request", "route", "statement", "status", "reason", "omitted", "proposal", "replay", "audit"}
    require(row.keys() <= fields | times and isinstance(row["reason"], str)
            and all(measurement(row[k]) for k in times & row.keys()), f"{model}: malformed attempt")
    for stage in ("audit", "replay", "proposal"):
        if stage == "proposal" and stage not in row:
            continue
        cost = row[stage]
        require(grades.natural(cost["processes"]) and cost.keys() <= {"processes", "cpu_s", "peak_mb"}
                and all(measurement(cost[k]) for k in cost.keys() - {"processes"}), f"{model}: wrong {stage} cost")


def check_ordinary(report: dict, source: Path, model: str, expected: str, actual: str) -> None:
    require("test_grade" not in report, f"{model}: unexpected ordinary test_grade")
    matched = expected == actual
    outcome = {k: v for k, v in target(actual).items() if v is not None}
    require(report["spec"] == str(source) and report["model"] == model
            and report["outcome"] == outcome and report["unchecked"] == []
            and report["expected"] == expected and report["expectation_matched"] is matched
            and report["passed"] is matched, f"{model}: wrong ordinary grade")
    trace = []
    if actual != "ok":
        action = "State::stop" if actual == "deadlock" else "State::jump"
        trace = [dict(action=None, args=[], state=dict(n=0)),
                 dict(action=action, args=[], state=dict(n=2))]
    if actual == PROPERTY and len(report["trace"]) == 3:
        # After reaching 2 the eventuality is discharged. The next product
        # state can stutter there or after one more jump (2 - n) back to 0.
        trace.append(dict(action="State::jump", args=[], state=dict(n=0)))
    exact(report["trace"], trace, f"{model}: wrong ordinary trace")
    loop = {key: report[key] for key in ("back_to", "back_step", "trace_kind") if key in report}
    if loop or actual == PROPERTY:
        back = loop.get("back_to")
        require(actual == PROPERTY and grades.natural(back) and back < len(trace), f"{model}: wrong ordinary loop")
        closing = dict(back_to=back)
        if back != len(trace) - 1:
            # live.rs::shortest reduces a repeating jump cycle to [0, 2].
            require(len(trace) == 2 and back == 0, f"{model}: invalid closing jump")
            closing["back_step"] = dict(action="State::jump", args=[])
        exact(loop, closing, f"{model}: wrong closing action")
    for key in ("version", "generated", "depth", "distinct"):
        require(grades.natural(report[key]), f"{model}: invalid {key}")
    require(report["version"] == 1 and measurement(report["seconds"]), f"{model}: wrong ordinary report")
    # All five pairs have a nonempty start. Each new BFS level adds a distinct state.
    depth, distinct = report["depth"], report["distinct"]
    require(0 < depth <= distinct <= report["generated"],
            f"{model}: inconsistent ordinary search counts, expected 0 < depth <= distinct <= generated")
    # Failure can count a new state before its level is complete.
    counts = report.get("distinct_by_depth", [])
    require(isinstance(counts, list) and len(counts) <= depth
            and all(grades.natural(n) and 0 < n <= distinct for n in counts),
            f"{model}: invalid ordinary distinct_by_depth")
    require(all(earlier <= later for earlier, later in pairwise(counts)),
            f"{model}: decreasing ordinary distinct_by_depth")


def check_duty(record: dict, ordinary: dict, model: str, expected: str, actual: str) -> str:
    """Check the grades.graded contract offline and bind the exact inherited duty."""
    result, proof = record["result"], record["test_grade"]
    request = result["receipt"]["request"]
    broken = actual != "ok"
    place = dict(position=2, index=0)
    setting = {INVARIANT: "invariants", STEP: "step_properties", PROPERTY: "properties"}.get(actual)
    slot = 0 if actual in (INVARIANT, STEP) else None
    grade = dict(position=3, expected=target(expected), actual=target(actual), matched=expected == actual,
                 setting=setting, occurrence=place if setting else None)
    exact(proof, dict(statement="GradeStatementV11.Claim", request=request, slot=slot, grade=grade),
          f"{model}: wrong grade duty")

    statement = {STEP: "Step", PROPERTY: "Temporal"}.get(expected, "Source") + "StatementV11.Claim"
    receipt = dict(request=request, statement=statement)
    status = "refuted" if broken else "verified-projected"
    scope = dict(omitted=[["expect", 3]], constraints=[], pending=[])
    want = dict(receipt=receipt, status=status, semantics="v1.1", engine="finite", scope=scope)
    route = "whole"
    if broken:
        route = {STEP: "edge", PROPERTY: "lasso"}.get(actual, "spans")
        failure = {
            INVARIANT: dict(predicateFalse=dict(slot=0)),
            STEP: dict(stepPropertyFalse=dict(slot=0)),
            PROPERTY: dict(propertyFalse=place),
            "deadlock": "deadlock",
        }[actual]
        want.update(failure=failure, states=len(ordinary["trace"]))
    if expected in ("ok", "deadlock"):
        want["omissions"] = [dict(setting=["expect", 3], reason={"test-expectation": expected})]
    elif expected == STEP:
        want["step_properties"] = dict(position=2, names=["unit"])
    elif expected == PROPERTY:
        temporal = dict(request=request, properties=[dict(place, standing="selected", open=False)])
        if broken:
            # Select.certifyLasso counts the entire trace. Loop.ending encodes
            # a final stutter as null where the ordinary report uses its index.
            states = [step["state"] for step in ordinary["trace"]]
            back = ordinary["back_to"]
            temporal["lasso"] = dict(states=states, back=None if back == len(states) - 1 else back)
        want["temporal"] = temporal
    exact(result, want, f"{model}: wrong raw verdict, scope or occurrence")
    require(grades.binds_failure(result, proof), f"{model}: grade disagrees with raw failure")
    return route


def check_side(side: dict, source: Path, model: str, expected: str, actual: str) -> str:
    require(side.keys() == {"command", "ordinary", "ordinary_exit", "raw", "raw_exit", "graded", "graded_exit",
                            "test_grade", "raw_attempts", "graded_attempts", "raw_attempt", "attempt"}
            and side["command"] == [BIN, "check", str(source), "--model", model], f"{model}: wrong grade case")
    code = int(actual != "ok")
    exact([side["ordinary_exit"], side["raw_exit"], side["graded_exit"]],
          [int(expected != actual), code, code], f"{model}: wrong ordinary, raw or graded exit")
    check_ordinary(side["ordinary"], source, model, expected, actual)
    raw, graded = side["raw"], side["graded"]
    require(raw.keys() == {"model", "experimental", "unsigned", "profile", "result"}
            and raw["model"] == model and raw["experimental"] is True and raw["unsigned"] is True
            and raw["profile"] == PROFILE, f"{model}: wrong grade response")
    exact(graded, dict(raw, test_grade=side["test_grade"]), f"{model}: grade changed the raw response")
    route = check_duty(graded, side["ordinary"], model, expected, actual)
    for call, selected in (("raw", "raw_attempt"), ("graded", "attempt")):
        attempts = side[call + "_attempts"]
        audit = selected_audit(call, attempts, graded)
        require(audit["route"] == route, f"{model}: wrong {call} route")
        exact(side[selected], audit, f"{model}: stale {call} audit")
        for row in attempts:
            require(row["route"] in ("proposed", "whole", route), f"{model}: wrong {call} route")
            check_costs(row, model)
    require(semantics(side["raw_attempts"]) == semantics(side["graded_attempts"]),
            f"{model}: grade changed the attempt sequence")
    return graded["test_grade"]["request"]


def validate_packet(text: str, revision: str, tools: dict[str, str]) -> dict:
    """Validate a complete diagnostic against external pins and checkout sources."""
    try:
        packet = json.loads(text, object_pairs_hook=unique, parse_float=invalid_number, parse_constant=invalid_number)
        require(packet.keys() == {"diagnostic", "revision", "run", "tools", "profiles", "ordinary", "flags",
                                  "grade_flag", "pairs"} and packet["diagnostic"] == "grade-pairs",
                "wrong grade diagnostic")
        require(re.fullmatch("[0-9a-f]{40}", revision) and packet["revision"] == revision
                and re.fullmatch("[0-9a-f]{32}", packet["run"]), "wrong revision or run")
        require(packet["tools"] == tools and tools.keys() == {BIN, *DUMPS, "lean"}
                and all(re.fullmatch("[0-9a-f]{64}", h) for h in tools.values()), "wrong tool digests")
        require(packet["profiles"] == DUMPS and packet["ordinary"] == ORDINARY
                and packet["flags"] == FLAGS and packet["grade_flag"] == grades.GRADE, "wrong command flags")
        pairs = packet["pairs"]
        require(pairs.keys() == PAIRS.keys(), "missing or unexpected grade pair")
        requests = set()
        for stem, (source, expected, broken) in PAIRS.items():
            pair = pairs[stem]
            entry = str(source)
            hashes = {path: digest(path) for path in files(entry)}
            require(pair.keys() == {"source", "sha256", "files", "ok", "bad"} and pair["source"] == entry
                    and pair["sha256"] == hashes[entry] and pair["files"] == hashes, f"{stem}: wrong side or source")
            for suffix, actual in (("ok", "ok"), ("bad", broken)):
                model = f"{stem}_{suffix}"
                request = check_side(pair[suffix], source, model, expected, actual)
                require(request not in requests, f"{model}: duplicate grade request")
                requests.add(request)
    except (KeyError, TypeError, IndexError, AttributeError, OSError) as error:
        raise ValueError("malformed grade evidence") from error
    return packet
