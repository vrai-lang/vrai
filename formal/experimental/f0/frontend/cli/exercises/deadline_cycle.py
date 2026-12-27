"""A deadline starts after the first answer. Only a later cycle can miss it forever."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def deadline_cycle(exercise: Exercise) -> None:
    from exercise import broken, recalled

    source = "deadline_cycle.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action start() -> State { State { n: 0 } }
    action tick(self) -> State { State { n: (self.n + 1) % 3 } }
    action divert(self) -> State {
        if self.n >= 3 { State { n: 7 - self.n } }
        else { any { self.tick(), { require self.n == 0; State { n: 3 } } } }
    }
    fn asks(self) -> Bool { self.n == 2 }
    fn answers(self) -> Bool { self.n == 1 }
    fn later() -> Temporal { within(100000) { leads_to(State::asks, State::answers) } }
    fn soon() -> Temporal { within(1) { leads_to(State::asks, State::answers) } }
}
model on_time {
    init = State::start;
    next = State::tick;
    properties = [State::later];
}
model missed { ..on_time; next = State::divert; }
model late { ..on_time; properties = [State::soon]; }
""")
    path = str(exercise.home / source)
    assert exercise.report(path, "on_time")["outcome"] == {"kind": "ok"}
    good = exercise.run(source, "on_time", "verified-full", cwd=exercise.home, room=())
    assert recalled(good) == [100000], good
    for model, name, bound in (("late", "soon", 1), ("missed", "later", 100000)):
        assert exercise.report(path, model)["outcome"] == {"kind": "property", "name": f"State::{name}"}
        bad = exercise.run(source, model, "refuted", cwd=exercise.home, room=())
        assert bad["failure"] == broken(2) and recalled(bad) == [bound], bad
        loop = bad["past"]["lasso"]
        if model == "missed":
            # Closing at the first repeated 0 would revisit the answer at 1.
            assert [s["n"] for s in loop["states"]] == [0, 1, 2, 0, 3, 4], loop
            assert loop["back"] == 4, loop
        else:
            # The answer is on this loop but costs two changes from the request.
            assert any(s["n"] == 1 for s in loop["states"][loop["back"]:]), loop
