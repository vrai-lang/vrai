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


def check_final_audit(model: str, attempts: list[dict], result: dict) -> None:
    last = attempts[-1]
    errors = []
    for key, expected in [("statement", result["receipt"]["statement"]), ("status", result["status"])]:
        actual = last.get(key, MISSING)
        if type(actual) is not type(expected) or actual != expected:
            detail = f"{key} expected {brief(expected)}, got {brief(actual)}"
            if actual is not MISSING and type(actual) is not type(expected):
                detail += f" ({type(actual).__name__} vs {type(expected).__name__})"
            errors.append(detail)
    for stage in ("replay", "audit"):
        count = processes(last, stage)
        if type(count) is not int or count <= 0:
            actual = brief(count) if count is MISSING else f"{brief(count)} ({type(count).__name__})"
            errors.append(f"{stage}.processes expected positive int, got {actual}")
    if not errors:
        return

    # Earlier attempts explain retries but can never supply the final verdict.
    start = max(0, len(attempts) - 6)
    lines = [f"{model} final audit failed: " + "; ".join(errors),
             f"attempts {start + 1}..{len(attempts)} of {len(attempts)}"]
    for i, attempt in enumerate(attempts[start:], start + 1):
        fields = [f"{key}={brief(attempt.get(key, MISSING))}"
                  for key in ("route", "status", "statement", "reason")]
        fields.extend(f"{key}={brief(processes(attempt, key))}" for key in ("replay", "audit"))
        lines.append(f"#{i} " + " ".join(fields))
    message = "\n".join(lines)
    print(message, file=sys.stderr)
    raise ValueError(message)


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
    log.write_text("")
    with redirect_stdout(sys.stderr):
        record = grades.graded(source, model, expected, actual, expected == actual)
    require(record["model"] == model and record["experimental"] is True and record["unsigned"] is True,
            (model, "wrong grade response"))
    check_duty(record)
    result = record["result"]
    receipt = result["receipt"]
    request = receipt["request"]
    attempts = [json.loads(line) for line in log.read_text().splitlines()]
    require(isinstance(request, str) and re.fullmatch("[0-9a-f]{64}", request) and attempts
            and all(a["model"] == model and a["request"] == request for a in attempts),
            (model, "wrong grade request"))
    check_final_audit(model, attempts, result)
    # graded checks both experimental exits against the actual kind and the
    # ordinary exit against matched. Its return value is the graded response.
    proof = record["test_grade"]
    raw_exit = int(proof["grade"]["actual"]["kind"] != "ok")
    require(result["status"] == ("refuted" if raw_exit else "verified-projected"), (model, result))
    return dict(raw_exit=raw_exit, ordinary_exit=int(not proof["grade"]["matched"]),
                raw={k: v for k, v in record.items() if k != "test_grade"}, test_grade=proof,
                attempt=attempts[-1])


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
