"""Fair target requests on closures larger than the temporal search graph."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def fair_quotient(exercise: Exercise) -> None:
    from test_corpus import corpus

    # The target sees only the exit. At stage 1 the source can turn back
    # indefinitely unless the exit is strongly fair.
    path = "fair_quotient.spock"
    exercise.place(path, """
struct Target { done: Bool }
impl Target {
    action start() -> Target { Target { done: false } }
    action finish(self) -> Target {
        require !self.done;
        Target { done: true }
    }
}
spec goal {
    init = Target::start;
    next = Target::finish;
    fairness = [weakly_fair(Target::finish)];
}

struct State { stage: Int, tag: Int }
impl State {
    action start() -> State {
        any t in 0..175 { State { stage: 0, tag: t } }
    }
    action turn(self) -> State {
        require self.stage < 2;
        Self { ..self, stage: 1 - self.stage }
    }
    action finish(self) -> State {
        require self.stage == 1;
        Self { ..self, stage: 2 }
    }
    action next(self) -> State { any { self.turn(), self.finish() } }
    fn image(self) -> Target { Target { done: self.stage == 2 } }
}
model exits {
    init = State::start;
    next = State::next;
    fairness = [weakly_fair(State::next), strongly_fair(State::finish)];
    refines = [goal via State::image];
    deadlock = false;
}
model cycles {
    ..exits;
    fairness = [weakly_fair(State::next)];
}
""")
    good, bad = [exercise.sent(path, model, cwd=exercise.home) for model in ("exits", "cycles")]
    for request, word in [(good, "holds"), (bad, "fails")]:
        engine = request["engine"]
        assert engine["fair"] == [word], engine.keys()
        assert len(engine["certificate"]["nodes"]) == 525
    proved = exercise.finite(good)
    assert proved["status"] == "verified-full", proved
    assert proved["receipt"]["statement"] == "FairRefineStatementV11.Claim"
    corpus["shaped"](proved)
    corpus["parity"]((path, "exits"), proved)
    # Even a forged positive engine answer must leave the target open.
    lied = exercise.finite(dict(bad, engine=dict(bad["engine"], fair=["holds"])))
    assert lied["status"] == "verified-projected", lied
    assert "refines" in dict(lied["scope"]["omitted"]), lied
