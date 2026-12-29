"""Live paired experimental grades. No matrix registration or coverage credit."""
from contextlib import redirect_stdout
import json
import os
from pathlib import Path
import re
import sys
import tempfile

import grades
from cases import BIN, DUMPS
from inventory import require
from run import digest

MISSING = object()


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
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request) and attempts
            and all(isinstance(a, dict) and a.get("model") == model and a.get("request") == request
                    for a in attempts), (model, call, "missing attempts or wrong grade request"))
    errors = []
    projected = "verified-projected"
    if len(attempts) == 2 and all(a.get("status") == projected for a in attempts):
        if receipt["statement"] == "TemporalStatementV11.Claim":
            selected, proposal = attempts
            proposal_statement = "SourceStatementV11.Claim"
            if record["test_grade"]["grade"]["expected"]["kind"] != "property":
                errors.append("expected a temporal property")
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
        if any(a.get("status") != "unverified" for a in attempts[:-1]):
            errors.append("unexpected prior verdict")
    if result["status"] == projected:
        # Both calls can log the same wrong omission, even after a timeout.
        scope = dict(omitted=selected.get("omitted"), constraints=[], pending=[])
        if json.dumps(scope, sort_keys=True) != json.dumps(result["scope"], sort_keys=True):
            errors.append("selected omitted must match receipt scope")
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


def check_duty(record: dict) -> None:
    # Each fixture inherits init and next, then one duty at 2 and expect at 3.
    # Even a consistent shift of the raw failure and proof must fail.
    proof = record["test_grade"]
    grade = proof["grade"]
    result = record["result"]
    place = dict(position=2, index=0)
    match grade["actual"]["kind"]:
        case "ok":
            setting, slot, failure = None, None, None
        case "deadlock":
            setting, slot, failure = None, None, "deadlock"
        case "invariant":
            setting, slot, failure = "invariants", 0, {"predicateFalse": {"slot": 0}}
        case "step_property":
            setting, slot, failure = "step_properties", 0, {"stepPropertyFalse": {"slot": 0}}
        case "property":
            setting, slot, failure = "properties", None, {"propertyFalse": place}
        case _:
            raise ValueError("unexpected grade outcome")
    observed = [grade["position"], result["scope"]["omitted"], grade["setting"],
                grade["occurrence"], proof["slot"], result.get("failure")]
    expected = [3, [["expect", 3]], setting, place if setting else None, slot, failure]
    # JSON comparison distinguishes false and 0.0 from the integer slot 0.
    require(json.dumps(observed, sort_keys=True) == json.dumps(expected, sort_keys=True),
            (record["model"], "wrong grade duty", observed))


def side(source: Path, model: str, expected: str, actual: str, log: Path) -> dict:
    raw_attempts: list[dict] = []

    def split_log() -> None:
        raw_attempts.extend(json.loads(line) for line in log.read_text().splitlines())
        log.write_text("")

    log.write_text("")
    with redirect_stdout(sys.stderr):
        record = grades.graded(source, model, expected, actual, expected == actual, between_checks=split_log)
    require(record["model"] == model and record["experimental"] is True and record["unsigned"] is True,
            (model, "wrong grade response"))
    check_duty(record)
    result = record["result"]
    attempts = [json.loads(line) for line in log.read_text().splitlines()]
    selected_audit("raw", raw_attempts, record)
    selected = selected_audit("graded", attempts, record)
    require(semantics(raw_attempts) == semantics(attempts), (model, "grade changed the attempt sequence"))
    # graded checks both experimental exits against the actual kind and the
    # ordinary exit against matched. Its return value is the graded response.
    proof = record["test_grade"]
    raw_exit = int(proof["grade"]["actual"]["kind"] != "ok")
    require(result["status"] == ("refuted" if raw_exit else "verified-projected"), (model, result))
    return dict(raw_exit=raw_exit, ordinary_exit=int(not proof["grade"]["matched"]),
                raw={k: v for k, v in record.items() if k != "test_grade"}, test_grade=proof,
                attempt=selected)


def collect(log: Path) -> dict:
    inv = "invariant(State::small)"
    step = "step_property(State::unit)"
    prop = "property(State::bounded)"
    pairs = {}
    requests = set()
    for source, stem, expected, broken in [
            (grades.EXPECT, "success", "ok", inv),
            (grades.DEADLOCK, "live", "deadlock", "deadlock"),
            (grades.EXPECT, "invariant", inv, inv),
            (grades.EXPECT, "step", step, step),
            (grades.EXPECT, "property", prop, prop)]:
        pair = dict(source=str(source), sha256=digest(source))
        for suffix, actual in [("ok", "ok"), ("bad", broken)]:
            model = f"{stem}_{suffix}"
            pair[suffix] = side(source, model, expected, actual, log)
            request = pair[suffix]["test_grade"]["request"]
            require(request not in requests, (model, "duplicate grade request"))
            requests.add(request)
        pairs[stem] = pair
    require(len(pairs) == 5 and len(requests) == 10, "incomplete grade pairs")
    return pairs


def main(revision: str) -> None:
    require(re.fullmatch("[0-9a-f]{40}", revision), "expected a full revision")
    tools = {binary: digest(binary) for binary in [BIN, *DUMPS]}
    with tempfile.TemporaryDirectory() as tmp:
        log = Path(tmp) / "attempts.jsonl"
        previous = os.environ.get("SPOCK_SOURCE_COSTS")
        os.environ["SPOCK_SOURCE_COSTS"] = str(log)
        try:
            pairs = collect(log)
        finally:
            if previous is None:
                del os.environ["SPOCK_SOURCE_COSTS"]
            else:
                os.environ["SPOCK_SOURCE_COSTS"] = previous
    print(json.dumps(dict(revision=revision, tools=tools, pairs=pairs), allow_nan=False))


if __name__ == "__main__":
    main(sys.argv[1])
