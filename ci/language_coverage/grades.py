"""Live experimental grade controls, outside the frozen language denominator."""
from collections.abc import Callable
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from cases import BIN, FLAGS
from inventory import require

PAIRS = Path("ci/language_pairs")
EXPECT = PAIRS / "last/expectations.spock"
DEADLOCK = PAIRS / "middle/deadlock.spock"
HISTORY = Path("spock/specs/history_idioms.spock")
GRADE = "--experimental-expectation-grade"


def check(source: Path, model: str, *args: str) -> tuple[int, dict]:
    run = subprocess.run([BIN, "check", source, "--model", model, *args], capture_output=True, text=True)
    require(run.stdout, (model, run.returncode, run.stderr[:500]))
    return run.returncode, json.loads(run.stdout)


def compared(source: Path, model: str, *, between_checks: Callable[[], None] | None = None,
             grade_first: bool = False) -> tuple[int, dict]:
    first = check(source, model, *FLAGS, *([GRADE] if grade_first else []))
    if between_checks is not None:
        between_checks()
    second = check(source, model, *FLAGS, *([] if grade_first else [GRADE]))
    (raw_code, raw), (code, record) = (second, first) if grade_first else (first, second)
    # Compare JSON types too: Python dict equality equates true with 1.
    stripped = {k: v for k, v in record.items() if k != "test_grade"}
    require(code == raw_code and json.dumps(stripped, sort_keys=True) == json.dumps(raw, sort_keys=True),
            (model, "grade changed the raw response", raw_code, code, raw, stripped))
    return code, record


def natural(value: object) -> bool:
    return type(value) is int and value >= 0


def occurrence(value: object) -> bool:
    return (isinstance(value, dict) and value.keys() == {"position", "index"}
            and natural(value["position"]) and natural(value["index"]))


def binds_failure(result: dict, proof: dict) -> bool:
    grade = proof["grade"]
    kind = grade["actual"]["kind"]
    failure = result.get("failure")
    if "slot" not in proof or "setting" not in grade or "occurrence" not in grade:
        return False
    setting, place, slot = grade["setting"], grade["occurrence"], proof["slot"]
    if kind in ("ok", "deadlock"):
        return (setting is None and place is None and slot is None
                and failure == (None if kind == "ok" else "deadlock"))
    if not occurrence(place) or not isinstance(failure, dict) or len(failure) != 1:
        return False
    if kind == "property":
        raw = failure.get("propertyFalse")
        return setting == "properties" and slot is None and occurrence(raw) and place == raw
    if not natural(slot):
        return False
    index, position = place["index"], place["position"]
    match kind, setting, failure:
        case "assumption", "assumptions", {"false": raw_slot}:
            entries = result.get("assumptions")
            if (result["receipt"].get("statement") != "AssumeStatementV11.Claim"
                    or not isinstance(entries, list) or slot >= len(entries)):
                return False
            # The first false assumption can differ from the expected target.
            entry = entries[slot]
            if not (isinstance(entry, dict) and isinstance(entry.get("name"), str)
                    and entry["name"] == grade["actual"]["name"]
                    and natural(entry.get("position")) and entry["position"] == position
                    and natural(entry.get("index")) and entry["index"] == index):
                return False
        case "step_property", "step_properties", {"stepPropertyFalse": {"slot": raw_slot}}:
            if "step_properties" in result:
                raw_position = result["step_properties"]["position"]
                if not natural(raw_position) or raw_position != position:
                    return False
        case "invariant", "invariants", {"predicateFalse": {"slot": raw_slot}}:
            # Plain predicates carry no source position. The live pairs
            # have no implicit range check before the written invariants.
            if "inductive" in result and result["inductive"]["position"] == position:
                return False
        case "invariant", "inductive", {"predicateFalse": {"slot": raw_slot}}:
            # Inductive slots follow ordinary predicates and skip duplicates.
            listed = result.get("inductive")
            name = grade["actual"]["name"]
            return (natural(raw_slot) and raw_slot == slot and listed is not None
                    and natural(listed["position"]) and listed["position"] == position
                    and index < len(listed["names"])
                    and listed["names"][index] in (name, name.rsplit("::", 1)[-1]))
        case _:
            return False
    return natural(raw_slot) and raw_slot == slot == index


def graded(source: Path, model: str, expected: str, actual: str, matched: bool, *,
           between_checks: Callable[[], None] | None = None) -> dict:
    ordinary, report = check(source, model, "--json", "--no-cache")
    kind, _, name = actual.partition("(")
    outcome = {"kind": kind}
    if name:
        outcome["name"] = name.removesuffix(")")
    require(report["outcome"] == outcome and report["unchecked"] == [] and ordinary == int(not matched),
            (model, report, ordinary))
    code, record = compared(source, model, between_checks=between_checks)
    result = record["result"]
    proof = record.get("test_grade")
    require(proof and proof["statement"] == "GradeStatementV11.Claim"
            and proof["request"] == result["receipt"]["request"], (model, record))
    grade = proof["grade"]
    want, _, target = expected.partition("(")
    require(grade["expected"] == dict(kind=want, name=target.removesuffix(")") or None)
            and grade["actual"] == dict(kind=kind, name=outcome.get("name"))
            and grade["matched"] is matched, (model, grade))
    # Stateless assumption replies carry omissions directly, without a state scope.
    if kind == "ok":
        status = "verified-projected" if "scope" in result else "assumptions-checked"
    else:
        status = "assumptions-refuted" if kind == "assumption" else "refuted"
    require(code == int(kind != "ok") and result.get("status") == status,
            (model, "wrong raw status or exit", status, code, result))
    omitted = result.get("scope", result)["omitted"]
    require(natural(grade["position"]) and omitted == [["expect", grade["position"]]]
            and natural(omitted[0][1]), (model, "expect position", omitted, grade))
    require(binds_failure(result, proof), (model, "grade disagrees with raw failure", result.get("failure"), proof))
    print(model, expected, actual, "matched" if matched else "mismatch", flush=True)
    return record


def open_grade(source: Path, model: str, status: str | None = None) -> dict:
    code, record = compared(source, model)
    require("test_grade" not in record and (status is None or record["result"]["status"] == status),
            (model, code, record))
    return record["result"]


def empty_controls() -> None:
    """The two suffixes describe raw results, independently of the inherited test."""
    success = graded(EXPECT, "empty_ok", "empty_init", "ok", False)
    require(success["result"]["receipt"]["statement"] == "SourceStatementV11.Claim"
            and success["result"]["scope"]["pending"] == []
            and success["test_grade"]["grade"]["position"] == 2, success)
    for ignore in (False, True):
        code, ordinary = check(EXPECT, "empty_bad", "--json", "--no-cache", *(["--ignore-expect"] if ignore else []))
        outcome = ordinary["outcome"]
        require(code == (150 if ignore else 0) and ordinary["expected"] == "empty_init"
                and outcome["kind"] == "error" and outcome["cause"] == "empty_init"
                and ordinary["expectation_matched"] is True and ordinary["passed"] is (not ignore)
                and ordinary["unchecked"] == ordinary["distinct_by_depth"] == ordinary["trace"] == []
                and all(natural(ordinary[k]) and ordinary[k] == 0 for k in ("generated", "distinct", "depth")),
                ("empty_bad", code, ordinary))
    code, empty = compared(EXPECT, "empty_bad")
    result = empty["result"]
    require(code == 15 and result.keys() == {"status", "scope", "reason"}
            and result["status"] == "unverified" and result["scope"] is None
            and isinstance(result["reason"], str) and result["reason"], empty)
    proof = empty.get("test_grade")
    require(isinstance(proof, dict) and isinstance(proof.get("request"), str)
            and re.fullmatch("[0-9a-f]{64}", proof["request"]) and proof["request"] != "0" * 64
            and proof["request"] != success["test_grade"]["request"], empty)
    target = dict(kind="empty_init", name=None)
    expected = dict(statement="GradeStatementV11.Claim", request=proof["request"], slot=None,
                    grade=dict(position=2, expected=target, actual=target, matched=True, setting=None, occurrence=None))
    require(json.dumps(proof, sort_keys=True) == json.dumps(expected, sort_keys=True), empty)
    for model, answer in (("empty_ok", success), ("empty_bad", empty)):
        reverse_code, reverse = compared(EXPECT, model, grade_first=True)
        require(reverse_code == (15 if model == "empty_bad" else 0)
                and json.dumps(reverse, sort_keys=True) == json.dumps(answer, sort_keys=True),
                (model, "grade changed with call order", reverse))
    print("empty_bad empty_init matched, ordinary raw 150, unverified 15 in both orders", flush=True)


def controls(home: Path) -> None:
    # The labels are independent of the raw-success suffixes in the old fixtures.
    inv = "invariant(State::small)"
    step = "step_property(State::unit)"
    prop = "property(State::bounded)"
    for file, safe, broken, want, bug in [
            (EXPECT, "success_ok", "success_bad", "ok", inv),
            (DEADLOCK, "live_ok", "live_bad", "deadlock", "deadlock"),
            (EXPECT, "invariant_ok", "invariant_bad", inv, inv),
            (EXPECT, "step_ok", "step_bad", step, step),
            (EXPECT, "property_ok", "property_bad", prop, prop)]:
        graded(file, safe, want, "ok", want == "ok")
        graded(file, broken, want, bug, want != "ok")
        if "(" in want:
            bare = want.partition("(")[0]
            source = home / f"{bare}.spock"
            source.write_text(file.read_text().replace(f"expect = {want};", f"expect = {bare};"))
            graded(source, safe, bare, "ok", False)
            graded(source, broken, bare, bug, True)

    past = "property(State::p_since)"
    history = graded(HISTORY, "skip_native", past, past, True)
    require(history["test_grade"]["grade"]["occurrence"] == {"position": 11, "index": 0}, history)

    fixture = home / "duties.spock"
    fixture.write_text(EXPECT.read_text().replace("impl State {", """impl State {
    fn even(self) -> Bool { self.n % 2 == 0 }
    fn moves(self, after: State) -> Bool { self.n != after.n }""") + """
model two { ..base; next = State::jump; invariants = [State::small, State::even];
    step_properties = [State::moves]; expect = invariant(State::small); }
model swapped { ..two; expect = invariant(State::even); }
model other { ..two; expect = step_property(State::moves); }
model sibling { ..two; properties = [State::bounded]; }
model extra { ..base; next = State::jump; inductive = [State::small]; expect = invariant(State::small); }
model none_listed { ..base; expect = invariant; }
model absent { ..base; expect = invariant(State::small); }
model no_steps { ..base; expect = step_property; }
model no_properties { ..base; expect = property; }
model no_assumptions { ..base; expect = assumption; }
model disabled { ..base; deadlock = false; expect = deadlock; }
""")
    evidence = []
    for model, target, matched in [("two", inv, True), ("swapped", "invariant(State::even)", False),
                                   ("other", "step_property(State::moves)", False)]:
        test = graded(fixture, model, target, inv, matched)
        result = test["result"]
        evidence.append((result["receipt"]["statement"], result["failure"], result["states"], result["scope"],
                         result["step_properties"], test["test_grade"]["grade"]["occurrence"]))
    require(evidence[0] == evidence[1] == evidence[2], evidence)
    code, raw = compared(fixture, "sibling")
    require(code == 1 and "test_grade" not in raw
            and {k for k, _ in raw["result"]["scope"]["omitted"]} == {"expect", "properties"}, raw)
    extra = graded(fixture, "extra", inv, inv, True)
    require(extra["test_grade"]["grade"]["setting"] == "inductive", extra)
    graded(fixture, "none_listed", "invariant", "ok", False)
    for model in ("absent", "no_steps", "no_properties", "no_assumptions", "disabled"):
        require("engine refused" in open_grade(fixture, model, "unverified")["reason"], model)
    empty_controls()

    assumptions = home / "assume.spock"
    assumptions.write_text((PAIRS / "last/assumptions.spock").read_text() + """
fn divides() -> Bool { 1 / N == 1 }
model bare { ..alone_ok; expect = assumption; }
model named { ..alone_ok; expect = assumption(positive); }
model false_bare { ..bare; const N = 0; }
model false_named { ..named; const N = 0; }
model fault { ..false_named; assumptions = [divides]; expect = assumption(divides); }
model fault_bare { ..fault; expect = assumption; }
model first { ..false_named; assumptions = [positive, divides]; expect = assumption(divides); }
model absent { ..named; expect = assumption(divides); }
model stateful { ..admitted_ok; expect = assumption(positive); }
model rejected { ..stateful; const N = 0; }
model stateful_bare { ..stateful; expect = assumption; }
""")
    for model, expected in [("bare", "assumption"), ("named", "assumption(positive)")]:
        graded(assumptions, model, expected, "ok", False)
        failed = graded(assumptions, "false_" + model, expected, "assumption(positive)", True)
        require(failed["result"]["failure"] == {"false": 0}, failed)
    for model in ("fault", "fault_bare"):
        require(open_grade(assumptions, model, "assumptions-refuted")["failure"] == {"undefined": 0}, model)
    graded(assumptions, "first", "assumption(divides)", "assumption(positive)", False)
    require("engine refused" in open_grade(assumptions, "absent", "unverified")["reason"], "absent")
    for model in ("stateful", "rejected", "stateful_bare"):
        open_grade(assumptions, model)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("grade controls require unoptimized Python")
    with tempfile.TemporaryDirectory() as tmp:
        controls(Path(tmp))
    print("experimental grade controls passed")
