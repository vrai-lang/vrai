"""Live experimental grade controls, outside the frozen language denominator."""
import json
from pathlib import Path
import subprocess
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


def compared(source: Path, model: str) -> tuple[int, dict]:
    raw_code, raw = check(source, model, *FLAGS)
    code, record = check(source, model, *FLAGS, GRADE)
    # Compare JSON types too: Python dict equality equates true with 1.
    stripped = {k: v for k, v in record.items() if k != "test_grade"}
    require(code == raw_code and json.dumps(stripped, sort_keys=True) == json.dumps(raw, sort_keys=True),
            (model, "grade changed the raw response", raw_code, code, raw, stripped))
    return code, record


def graded(source: Path, model: str, expected: str, actual: str, matched: bool) -> dict:
    ordinary, report = check(source, model, "--json", "--no-cache")
    kind, _, name = actual.partition("(")
    outcome = {"kind": kind}
    if name:
        outcome["name"] = name.removesuffix(")")
    require(report["outcome"] == outcome and report["unchecked"] == [] and ordinary == int(not matched),
            (model, report, ordinary))
    code, record = compared(source, model)
    result = record["result"]
    proof = record.get("test_grade")
    require(proof and proof["statement"] == "GradeStatementV11.Claim"
            and proof["request"] == result["receipt"]["request"], (model, record))
    grade = proof["grade"]
    want, _, target = expected.partition("(")
    require(grade["expected"] == dict(kind=want, name=target.removesuffix(")") or None)
            and grade["actual"] == dict(kind=kind, name=outcome.get("name"))
            and grade["matched"] is matched, (model, grade))
    require(code == int(kind != "ok") and (result["status"] in {"refuted", "assumptions-refuted"}) == bool(code),
            (model, result))
    omitted = result.get("scope", result)["omitted"]
    require(omitted == [["expect", grade["position"]]], (model, result))
    if name:
        require(grade["occurrence"] is not None and grade["setting"], grade)
    print(model, expected, actual, "matched" if matched else "mismatch", flush=True)
    return record


def open_grade(source: Path, model: str, status: str | None = None) -> dict:
    code, record = compared(source, model)
    require("test_grade" not in record and (status is None or record["result"]["status"] == status),
            (model, code, record))
    return record["result"]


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
    open_grade(EXPECT, "empty_ok")
    open_grade(EXPECT, "empty_bad", "unverified")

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
    with tempfile.TemporaryDirectory() as tmp:
        controls(Path(tmp))
    print("experimental grade controls passed")
