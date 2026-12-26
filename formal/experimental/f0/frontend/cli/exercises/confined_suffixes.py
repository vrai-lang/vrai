"""A response must hold from later positions as well as admitted starts."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def confined_suffixes(exercise: Exercise) -> None:
    from exercise import CONSENT, broken, within

    source = "bounded_responses.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: (self.n + 1) % 40 } }
    fn legal(self) -> Bool { self.n < 40 }
    fn replies() -> Temporal {
        all k in 1..17 {
            leads_to(fn(s: State) { s.n == k }, fn(s: State) { s.n == k + 1 })
        }
    }
    fn wrong() -> Temporal {
        leads_to(fn(s: State) { s.n == 3 }, fn(s: State) { s.n == 40 })
    }
}
model cycle {
    init = State::init;
    next = State::next;
    constraints = [State::legal];
    fairness = [weakly_fair(State::next)];
    properties = [State::replies];
}
model late {
    ..cycle;
    properties = [State::wrong];
}
""")
    # The whole products need at least 40 * 2 * 16 arcs. Only one state triggers each reply.
    good = exercise.run(source, "cycle", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(good) == [(" ".join(["live"] * 16), True)] and not good["scope"]["omitted"], good
    bad = exercise.run(source, "late", "refuted", cwd=exercise.home, room=())
    assert bad["failure"] == broken(4) and bad["confined"]["lasso"]["states"], bad
