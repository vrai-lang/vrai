"""A small constrained state table can still have too many pending arcs."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def dense_replies(exercise: Exercise) -> None:
    from exercise import CONSENT, within

    source = "dense_replies.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State { State { x: 0 } }
    action change(self) -> State { any x in 0..36 { State { x } } }
    action finish(self) -> State { require self.x < 36; State { x: 36 } }
    action early(self) -> State { require self.x < 35; self.finish() }
    action next(self) -> State { any { self.change(), self.finish(), State { x: 37 } } }
    fn inside(self) -> Bool { self.x <= 36 }
    fn waiting(self) -> Bool { self.x < 36 }
    fn done(self) -> Bool { self.x == 36 }
    fn starts_waiting() -> Temporal { State::waiting }
    fn completes() -> Temporal { leads_to(State::waiting, State::done) }
}
model dense {
    init = State::init;
    next = State::next;
    constraints = [State::inside];
    fairness = [weakly_fair(State::finish)];
    properties = [State::starts_waiting, State::completes];
}
model stalls {
    ..dense;
    fairness = [weakly_fair(State::early)];
}
""")
    # All 36 waiting states can reach each other. Even with one stutter
    # per state that gives 1,296 pending arcs on a 37-state table.
    good = exercise.run(source, "dense", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(good) == [("initial", True), ("live", True)], good
    assert not good["scope"]["omitted"], good
    # State 35 can be reached after the start. Stuttering there is fair.
    bad = exercise.run(source, "stalls", "refuted", CONSENT, cwd=exercise.home, room=())
    assert dict(x=35) in bad["confined"]["lasso"]["states"], bad
