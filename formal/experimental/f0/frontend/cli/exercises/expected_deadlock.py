"""Matching a deadlock expectation cannot turn a deadlock into a proof."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def expected_deadlock(exercise: Exercise) -> None:
    from exercise import CONSENT, CONSENT_REQUIRED, EXPECTS

    source = exercise.home / "expected-deadlock.spock"
    source.write_text(EXPECTS % ("count", "within", "expect = deadlock;") + """
model wraps { ..m; next = State::wrap; }
""")
    for model, status in [("m", "refuted"), ("wraps", "verified-projected")]:
        ordinary = exercise.report(str(source), model)
        assert ordinary["expectation_matched"] == (model == "m"), ordinary
        denied = exercise.run(str(source), model, "unverified", room=())
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        found = exercise.run(str(source), model, status, CONSENT, room=())
        assert found["scope"]["omitted"] == [["expect", 3]], found
        assert found["omissions"] == [dict(setting=["expect", 3], reason={"test-expectation": "deadlock"})], found
        if model == "m":
            assert ordinary["outcome"] == dict(kind="deadlock"), ordinary
            assert found["failure"] == "deadlock" and found["states"] == len(ordinary["trace"]) == 3, found
        else:
            assert ordinary["outcome"] == dict(kind="ok") and "failure" not in found, found
