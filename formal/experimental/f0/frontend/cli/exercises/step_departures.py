"""Changing exits, stutters and ambiguous two-state safety checks."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def step_departures(exercise: Exercise) -> None:
    from exercise import broken

    source = exercise.home / "departures.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action cycle(self) -> State { any { self, State { n: (self.n + 1) % 3 } } }
    action split(self) -> State { any { State { n: 1 }, State { n: 2 } } }
    fn forward(s: State, t: State) -> Bool { t.n == (s.n + 1) % 3 }
    fn advances() -> Temporal { always(State::forward) }
    fn avoids_two() -> Temporal { always(fn(s: State, t: State) { t.n != 2 }) }
    fn returns() -> Temporal { always(fn(s: State, t: State) { t.n != 0 }) }
}
model cycle_ok {
    init = State::init;
    next = State::cycle;
    properties = [State::advances];
}
model last_bad { ..cycle_ok; properties = [State::returns]; }
model mixed { ..cycle_ok; next = State::split; }
model interior { ..cycle_ok; properties = [State::avoids_two]; }
""")
    # Explicit stutters satisfy always even though forward(s, s) is false.
    for model, edge in [("cycle_ok", None), ("last_bad", [2, 0]), ("mixed", [0, 2]), ("interior", [1, 2])]:
        report = exercise.report(str(source), model)
        kind = "ok" if edge is None else "step_property"
        assert report["outcome"]["kind"] == kind and not report["unchecked"], report
        if edge is not None:
            assert [step["state"]["n"] for step in report["trace"][-2:]] == edge, report
    exercise.run(str(source), "cycle_ok", "verified-full", room=())
    last = exercise.run(str(source), "last_bad", "refuted", room=())
    assert last["failure"] == broken(2), last
    # The return can be the edge that closes the lasso.
    loop = last["behavior"]["lasso"]
    path = [state["n"] for state in loop["states"]]
    if loop["back"] is not None:
        path.append(path[loop["back"]])
    assert (2, 0) in zip(path, path[1:]), last
    # Neither a choice of good and bad exits nor a bad exit inside the
    # noninitial region can be identified by this change of region.
    for model in ("mixed", "interior"):
        exercise.run(str(source), model, "unverified", room=())
