"""The ranking reader keeps the same obligation for single and bracketed settings."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def ranking_settings(exercise: Exercise) -> None:
    from exercise import CONSENT, ROOT

    countdown = ROOT / "formal/experimental/f0/frontend/v11_rank/controls/countdown.spock"
    source = exercise.home / "single_ranking.spock"
    source.write_text(countdown.read_text() + """
model listed { ..finishes; expect = ok; }
model bare {
    ..listed;
    properties = State::completes;
    fairness = weakly_fair(State::work);
    rankings = ranking(State::completes, [(State::rank, State::work)]);
}
model paused {
    ..bare;
    next = State::halting_step;
    fairness = weakly_fair(State::halting);
    rankings = ranking(State::completes, [(State::rank, State::halting)]);
}
""")

    # The expectation stays open. The ranking must be checked in both spellings.
    for model in ("listed", "bare"):
        assert exercise.report(str(source), model)["outcome"] == dict(kind="ok")
        found = exercise.run(str(source), model, "verified-projected", CONSENT, room=())
        assert found["scope"]["omitted"] == [["expect", 7]], found
        assert found["ranking"] == dict(fairness=2, helper="work", index=0, position=5,
                                        properties=4, property="completes"), found

    # The helper can no longer run at 1. Ordinary Spock finds an infinite wait.
    engine = exercise.report(str(source), "paused")
    assert engine["outcome"] == dict(kind="property", name="State::completes"), engine
    bad = exercise.run(str(source), "paused", "refuted", CONSENT, room=())
    assert bad["failure"] == {"propertyFalse": dict(position=4, index=0)}, bad
    assert "ranking" not in bad and bad["scope"]["omitted"] == [["rankings", 5], ["expect", 7]], bad
