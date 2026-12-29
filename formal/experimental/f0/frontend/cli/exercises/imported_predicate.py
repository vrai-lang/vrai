"""A receipt for an imported predicate must not survive a change to its bound."""
from __future__ import annotations

import json
from hashlib import sha256
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_predicate(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, judged

    folder = exercise.home / "predicate"
    folder.mkdir()
    counter = folder / "counter.spock"
    counter.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
}
fn bounded() -> Temporal { always(fn(s: State) -> Bool { s.n <= 1 }) }
""")
    source = folder / "check.spock"
    source.write_text("""
use counter;
model safe {
    init = counter::State::init;
    next = counter::State::next;
    properties = [counter::bounded];
}
model inferred { ..safe; properties = [always(fn(s) { s.n <= 1 })]; }
model unsafe {
    ..safe;
    properties = [always(fn(s: counter::State) -> Bool { s.n < 1 })];
}
""")
    path = str(source)
    ordinary = exercise.report(path, "unsafe")
    assert ordinary["outcome"] == {"kind": "invariant", "name": "property 1"}, ordinary
    inline = exercise.run(path, "unsafe", "refuted", room=())
    assert inline["failure"] == broken(2), inline

    def check(model: str, holds: bool) -> dict:
        report = exercise.report(path, model)
        print(json.dumps(report), flush=True)
        expected = {"kind": "ok"} if holds else {"kind": "invariant", "name": "counter::bounded"}
        assert report["outcome"] == expected and not report["unchecked"], report

        # Match the consent and limits that request() and tampered() use.
        digest = sha256(exercise.request(path, model)).hexdigest()
        result = exercise.run(path, model, "verified-full" if holds else "refuted", CONSENT, keep_receipt=True)
        receipt, temporal = result["receipt"], result["temporal"]
        assert receipt["request"] == temporal["request"] == digest, result
        assert receipt["statement"] == "TemporalStatementV11.Claim" and result["engine"] == "finite", result
        assert temporal["properties"] == judged(True, position=2), result
        if not holds:
            states = [{"n": 0}, {"n": 1}]
            assert [step["state"] for step in report["trace"]] == states, report
            assert result["failure"] == broken(2) and not result["scope"]["omitted"], result
            assert temporal["lasso"]["states"][:2] == states, result
        return result

    good = check("safe", True)
    check("inferred", True)
    exercise.mutate(str(counter.relative_to(exercise.home)), str(counter), ("s.n <= 1", "s.n < 1"))
    failed = check("safe", False)
    assert good["receipt"]["request"] != failed["receipt"]["request"], failed
    check("inferred", True)

    exercise.tampered("old imported bound", f"result = {good!r}", "stale receipt", path, "safe")
    exercise.tampered("wrong occurrence", "result['failure']['propertyFalse']['index'] = 1",
                      "property drift", path, "safe")
    exercise.tampered("wrong failure kind", "result['failure'] = 'deadlock'", "property drift", path, "safe")
