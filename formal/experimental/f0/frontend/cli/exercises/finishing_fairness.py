"""Weak and strong requests for an action that can finish a run."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def finishing_fairness(exercise: Exercise) -> None:
    from exercise import broken

    source = exercise.home / "finishing.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action turn(self) -> State { require self.n < 2; State { n: 1 - self.n } }
    action first(self) -> State { require self.n == 0; State { n: 1 } }
    action leave(self) -> State { require self.n == 1; any { self, State { n: 2 } } }
    action run(self) -> State { any { self.turn(), self.leave(), self } }
    action restart(self) -> State {
        any { self.run(), { require self.n == 2; State { n: 0 } } }
    }
    fn strong() -> Temporal { strongly_fair(State::leave) }
    fn weak() -> Temporal { weakly_fair(State::leave) }
}
model base {
    init = State::init;
    next = State::run;
    fairness = [weakly_fair(State::turn), weakly_fair(State::leave)];
    properties = [State::weak];
}
model missed { ..base; properties = [State::strong]; }
model direct { ..base; properties = [strongly_fair(State::leave)]; }
model enough { ..missed; fairness = [strongly_fair(State::leave)]; }
model mixed {
    ..enough;
    fairness = [weakly_fair(State::turn), strongly_fair(State::leave)];
    properties = [weakly_fair(State::first), State::strong];
}
model parked { ..base; fairness = []; properties = [weakly_fair(State::leave)]; }
model again { ..enough; next = State::restart; }
model missed_restart { ..missed; next = State::restart; }
model counted { ..base; properties = [strongly_fair(State::turn)]; }
""")

    def compare(model: str, status: str, failure: str = "") -> dict:
        engine = exercise.report(str(source), model)
        expected = {"kind": "property", "name": failure} if failure else {"kind": "ok"}
        assert engine["outcome"] == expected and not engine["unchecked"], engine
        return exercise.run(str(source), model, status, room=())

    # On the 0,1 cycle the action is disabled infinitely often but never permanently.
    for model, name in (("missed", "State::strong"), ("direct", "property 1")):
        failed = compare(model, "refuted", name)
        assert failed["failure"] == broken(3) and failed["behavior"]["lasso"]["states"], failed
    for model in ("base", "enough"):
        full = compare(model, "verified-full")
        assert [p["open"] for p in full["behavior"]["properties"]] == [False], full
    # first disables itself but leaves turn enabled. Only independent weak expansion
    # can prove that request. The strong request needs the finishing action.
    mixed = compare("mixed", "verified-full")
    assert [p["open"] for p in mixed["behavior"]["properties"]] == [False, False], mixed
    # No assumption forces a move from 1. A self result does not count as taking the action.
    parked = compare("parked", "refuted", "property 1")
    assert parked["failure"] == broken(3), parked
    # Both actions can now be taken infinitely often. Ignoring that possibility would
    # manufacture a refutation of a formula that Spock says holds.
    for model in ("again", "counted"):
        compare(model, "unverified")
    # The same guard must also block the lasso if Spock can still refute the property.
    compare("missed_restart", "unverified", "State::strong")
