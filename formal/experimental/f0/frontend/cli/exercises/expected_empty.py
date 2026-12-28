"""An expected empty start supplies no proof of a state invariant."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def expected_empty(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, EXPECTS

    source = exercise.home / "expected-empty.spock"
    source.write_text(EXPECTS % ("wrap", "within", "expect = empty_init;") + """
impl State {
    action disabled() -> State { require false; State { n: 0 } }
}
model empty { ..m; init = State::disabled; }
""")
    path = str(source)
    ordinary = exercise.report(path, "m")
    assert ordinary["outcome"] == dict(kind="ok") and not ordinary["expectation_matched"], ordinary
    denied = exercise.run(path, "m", "unverified", room=())
    assert denied["reason"].startswith(CONSENT_REQUIRED), denied
    found = exercise.run(path, "m", "verified-projected", CONSENT, room=())
    assert found["scope"]["omitted"] == [["expect", 3]], found
    assert found["omissions"] == [dict(setting=["expect", 3], reason={"test-expectation": "empty_init"})], found

    empty = exercise.report(path, "empty")
    assert empty["outcome"]["cause"] == "empty_init" and empty["expectation_matched"], empty
    refused = exercise.run(path, "empty", "unverified", CONSENT, room=())
    assert refused["reason"] == "engine refused: " + empty["outcome"]["message"], refused
    raw = exercise.finite(dict(graph=exercise.graph(path), model="empty", consent=True, limit=10_000))
    assert raw["status"] == "unverified" and raw["reason"] == "unsupported source: stop: no initial state", raw
