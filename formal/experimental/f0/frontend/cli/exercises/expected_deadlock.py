"""A deadlock expectation cannot hide a false invariant at the end of the same path."""
from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def expected_deadlock(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, EXPECTS
    from smoke import need_json

    source = exercise.home / "expected-deadlock.spock"
    source.write_text(EXPECTS % ("count", "within", "expect = deadlock;") + """
model wraps { ..m; next = State::wrap; }
model breaks_low { ..m; invariants = [State::low]; }
""")
    path = str(source)
    source_digest = sha256(source.read_bytes()).hexdigest()
    scope = dict(omitted=[["expect", 3]], constraints=[], pending=[])
    trace = [
        dict(action=None, args=[], state=dict(n=0)),
        dict(action="State::count", args=[], state=dict(n=1)),
        dict(action="State::count", args=[], state=dict(n=2)),
    ]

    def assessed(row: dict, matched: bool) -> bool:
        return (row["expected"] == "deadlock" and row["unchecked"] == []
                and row["expectation_matched"] is matched and row["passed"] is matched)

    def compare(model: str, outcome: dict, failure: str | dict | None) -> tuple[dict, dict]:
        ordinary = exercise.report(path, model)
        denied = exercise.run(path, model, "unverified", room=())
        status = "verified-projected" if failure is None else "refuted"
        found = exercise.run(path, model, status, CONSENT, room=(), keep_receipt=True)
        print(json.dumps(dict(source=source_digest, ordinary=ordinary, denied=denied, result=found)), flush=True)

        assert ordinary["outcome"] == outcome and assessed(ordinary, model == "m"), ordinary
        need_json(ordinary["trace"], [] if model == "wraps" else trace)
        assert "back_to" not in ordinary, ordinary
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        need_json(denied["scope"], scope)
        need_json(found["scope"], scope)
        need_json(found["omissions"], [dict(setting=["expect", 3], reason={"test-expectation": "deadlock"})])
        assert not {"expectation_matched", "passed", "test_grade"} & found.keys(), found
        request = exercise.request(path, model)
        assert json.loads(request)["model"] == model, model
        need_json(found["receipt"], dict(statement="SourceStatementV11.Claim", request=sha256(request).hexdigest()))
        if failure is None:
            assert "failure" not in found, found
        else:
            need_json(found["failure"], failure)
            need_json(found["states"], len(trace))
        return ordinary, found

    _, deadlock = compare("m", dict(kind="deadlock"), "deadlock")
    _, wraps = compare("wraps", dict(kind="ok"), None)
    # The implicit range check occupies slot 0. At n = 2 only the listed predicate fails.
    ordinary, low = compare("breaks_low", dict(kind="invariant", name="State::low"), {"predicateFalse": {"slot": 1}})
    assert len({result["receipt"]["request"] for result in (deadlock, wraps, low)}) == 3
    for passed in (False, True):
        invented = dict(ordinary, expectation_matched=True, passed=passed)
        assert not assessed(invented, False), invented
    print("rejected invented deadlock match with either pass flag", flush=True)
    exercise.tampered("deadlock receipt for low", f"result['receipt'] = {deadlock['receipt']!r}",
                      "stale receipt", path, "breaks_low")
    # Even with the right receipt, the wrapping success contradicts the engine's counterexample.
    exercise.tampered("wrapping success for low", f"result = dict({wraps!r}, receipt=result['receipt'])",
                      "engine disagrees: it found a violation", path, "breaks_low")
