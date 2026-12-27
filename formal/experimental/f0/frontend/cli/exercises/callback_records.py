"""Sequence callbacks retain the record type of their enclosing impl."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def callback_records(exercise: Exercise) -> None:
    source = exercise.home / "readings.spock"
    source.write_text("""
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }

struct Sensor { scale: Int, value: Int }
impl Sensor {
    fn calibrated(self) -> Seq<Int> {
        map_seq([1, 3], fn(v) {
            let sample: Self = Self { ..self, value: v };
            sample.scale * sample.value
        })
    }
}

struct State { gain: Int, offset: Int }
impl State {
    action init() -> State { State { gain: 0, offset: 5 } }
    action next(self) -> State { Self { ..self, gain: 1 - self.gain } }
    action jump(self) -> State { Self { ..self, gain: 2 - self.gain } }

    fn checked(self) -> Bool {
        let measured = Sensor { scale: self.gain + 1, value: 0 }.calibrated();
        let adjusted = measured.map(fn(v) {
            let reading = Self { ..self, gain: v };
            reading.offset + reading.gain
        });
        adjusted == [self.gain + 6, 3 * self.gain + 8] && adjusted[1] <= 11
    }
}

model calibrated { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..calibrated; next = State::jump; }
""")
    # Both closures take and return Int, but each updates its own receiver.
    ok = exercise.report(str(source), "calibrated")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["gain"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "calibrated", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
