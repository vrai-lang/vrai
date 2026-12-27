"""Only strong fairness forces a repeatedly enabled exit."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def strong_setting(exercise: Exercise) -> None:
    from exercise import broken

    source = exercise.home / "strong-setting.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action turn(self) -> State { require self.n < 2; State { n: 1 - self.n } }
    action finish(self) -> State { require self.n == 1; State { n: 2 } }
    action run(self) -> State { any { self.turn(), self.finish() } }
    fn done(self) -> Bool { self.n == 2 }
    fn finishes() -> Temporal { eventually(State::done) }
}
model required {
    init = State::init;
    next = State::run;
    fairness = [weakly_fair(State::run), strongly_fair(State::finish)];
    properties = [State::finishes];
    deadlock = false;
}
model missed {
    ..required;
    fairness = [weakly_fair(State::run), weakly_fair(State::finish)];
}
""")
    path = str(source)
    assert exercise.report(path, "required")["outcome"] == dict(kind="ok")
    exercise.run(path, "required", "verified-full", room=())

    ordinary = exercise.report(path, "missed")
    assert ordinary["outcome"] == dict(kind="property", name="State::finishes"), ordinary
    assert [step["state"]["n"] for step in ordinary["trace"]] == [0, 1] and ordinary["back_to"] == 0, ordinary
    failed = exercise.run(path, "missed", "refuted", room=())
    assert failed["failure"] == broken(3) and not failed["scope"]["omitted"], failed
    assert failed["temporal"]["lasso"] == dict(back=0, states=[dict(n=0), dict(n=1)]), failed
