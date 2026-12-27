"""A free action supplies a reading to a sequence callback."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def action_callback_inputs(exercise: Exercise) -> None:
    source = exercise.home / "action_callback_inputs.spock"
    source.write_text("""
struct State { n: Int }

action sample(s: State) -> State {
    any { s, State { n: 1 - s.n } }
}

fn clamp(n: Int) -> Int { if n > 1 { 1 } else { n } }

impl State {
    action init() -> State { State { n: 0 } }
    action calibrate(self, gain: Int) -> State {
        let reading = sample(self);
        let scale = one_of({0, gain});
        let clipped = clamp(reading.n);
        let scaled = [clipped].map(fn(v) { v * scale });
        State { n: scaled.head() }
    }
    action next(self) -> State { self.calibrate(1) }
    action jump(self) -> State { self.calibrate(2) }
    fn checked(self) -> Bool { self.n >= 0 && self.n <= 1 }
}

model calibrated { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..calibrated; next = State::jump; }
""")
    ok = exercise.report(str(source), "calibrated")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    assert ok["distinct"] == 2, ok
    exercise.run(str(source), "calibrated", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}} and result["states"] == 2, result
