"""Single temporal formulas on a large cycle, with no quantifier or family of fair actions."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def ordinary_cycles(exercise: Exercise) -> None:
    from exercise import broken, judged

    source = "ordinary_cycles.spock"
    exercise.place(source, """
struct State { phase: Int, tag: Int }
impl State {
    action init() -> State { State { phase: 0, tag: 0 } }
    action tick(self) -> State { Self { ..self, phase: (self.phase + 1) % 3 } }
    action skip(self) -> State { Self { ..self, phase: (self.phase + 1) % 2 } }
    action next(self) -> State {
        any { self.tick(), Self { ..self, tag: (self.tag + 1) % 171 } }
    }
    action wide_skip(self) -> State {
        any { self.skip(), Self { ..self, tag: (self.tag + 1) % 257 } }
    }
    fn waiting(self) -> Bool { self.phase == 1 }
    fn done(self) -> Bool { self.phase == 2 }
    fn reply() -> Temporal { leads_to(State::waiting, State::done) }
    fn nested() -> Temporal { always(State::waiting ==> eventually(State::done)) }
    fn visits() -> Temporal { always(eventually(State::done)) }
}
model clock {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::tick)];
    properties = [State::reply, State::nested, State::visits];
}
model missed {
    ..clock;
    next = State::skip;
    fairness = [weakly_fair(State::skip)];
    properties = [State::reply];
}
model skipped { ..missed; properties = [State::nested]; }
model absent { ..missed; properties = [State::visits]; }
model wide_miss { ..clock; next = State::wide_skip; fairness = [weakly_fair(State::skip)]; }
""")
    path = str(exercise.home / source)
    assert exercise.report(path, "clock")["outcome"] == {"kind": "ok"}
    good = exercise.run(source, "clock", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    assert good["receipt"]["statement"] == "TemporalStatementV11.Claim", good
    assert good["temporal"]["properties"] == judged(True, True, True), good
    for model, prop in (("missed", "reply"), ("skipped", "nested"), ("absent", "visits")):
        outcome = exercise.report(path, model)["outcome"]
        assert outcome == {"kind": "property", "name": f"State::{prop}"}, outcome
        bad = exercise.run(source, model, "refuted", cwd=exercise.home, room=())
        assert bad["failure"] == broken(3), bad
        loop = bad["temporal"]["lasso"]
        assert loop["back"] is not None and {s["phase"] for s in loop["states"][loop["back"]:]} == {0, 1}, loop

    # Two phases times 257 tags exceed the concrete product limit. No goal ever holds.
    assert exercise.report(path, "wide_miss")["outcome"] == {"kind": "property", "name": "State::reply"}
    request = exercise.sent(source, "wide_miss", cwd=exercise.home)
    assert request["engine"]["temporal"]["answers"][0] == "fails"
    exercise.withhold_temporal(request, 514, answers=3)
