"""Responses written as implications on a cycle too large for a concrete product."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def nested_response(exercise: Exercise) -> None:
    from exercise import broken

    source = "nested_response.spock"
    exercise.place(source, """
struct State { phase: Int, tag: Int }
impl State {
    action start() -> State { State { phase: 0, tag: 0 } }
    action tick(self, i: Int) -> State {
        require self.phase == i;
        Self { ..self, phase: (i + 1) % 3 }
    }
    action next(self) -> State {
        any { any i in 0..3 { self.tick(i) }, Self { ..self, tag: (self.tag + 1) % 171 } }
    }
    fn visits() -> Temporal {
        all i in 0..3 { always(eventually(fn(s: State) { s.phase == i })) }
    }
    fn answers() -> Temporal {
        all i in 0..3 {
            always((fn(s: State) { s.phase == i }) ==> eventually(fn(s: State) { s.phase == (i + 1) % 3 }))
        }
    }
}
model replies {
    init = State::start;
    next = State::next;
    fairness = [all i in 0..3 { weakly_fair(fn(s: State) { s.tick(i) }) }];
    properties = [State::answers];
}
model stalled {
    ..replies;
    fairness = [all i in 0..2 { weakly_fair(fn(s: State) { s.tick(i) }) }];
}
model returns { ..replies; properties = [State::visits]; }
model skips { ..stalled; properties = [State::visits]; }
""")
    path = str(exercise.home / source)
    for good, bad, prop in (("replies", "stalled", "answers"), ("returns", "skips", "visits")):
        assert exercise.report(path, good)["outcome"] == {"kind": "ok"}
        assert exercise.report(path, bad)["outcome"] == {"kind": "property", "name": f"State::{prop}"}
        result = exercise.run(source, good, "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
        assert [p["open"] for p in result["behavior"]["properties"]] == [False], result
        failure = exercise.run(source, bad, "refuted", cwd=exercise.home, room=())
        assert failure["failure"] == broken(3), failure
        loop = failure["behavior"]["lasso"]
        start = loop["back"] if loop["back"] is not None else -1
        assert {s["phase"] for s in loop["states"][start:]} == {2}, loop

        request = exercise.sent(source, bad, cwd=exercise.home)
        assert request["engine"]["temporal"]["answers"] == ["fails"]
        exercise.withhold_temporal(request, 513)
