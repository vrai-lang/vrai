"""An inline deadline and an imported free formula count the same changes."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_deadline(exercise: Exercise) -> None:
    from exercise import broken, recalled

    folder = exercise.home / "deadlines"
    folder.mkdir()
    (folder / "delivery.spock").write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State {
        if self.n < 2 { any { self, State { n: self.n + 1 } } } else { self }
    }
    fn waiting(self) -> Bool { self.n == 0 }
    fn delivered(self) -> Bool { self.n == 2 }
}
fn timely() -> Temporal { within(2) { leads_to(State::waiting, State::delivered) } }
""")
    source = folder / "requested.spock"
    source.write_text("""
use delivery;
model allowed {
    init = delivery::State::init;
    next = delivery::State::next;
    properties = [delivery::timely];
}
model late {
    ..allowed;
    properties = [within(1) { leads_to(delivery::State::waiting, delivery::State::delivered) }];
}
""")
    allowed = exercise.report(str(source), "allowed")
    assert allowed["outcome"] == {"kind": "ok"} and not allowed["unchecked"], allowed
    ordinary = exercise.report(str(source), "late")
    assert ordinary["outcome"] == {"kind": "property", "name": "property 1"}, ordinary
    full = exercise.run(str(source), "allowed", "verified-full", room=())
    assert recalled(full) == [2], full
    failed = exercise.run(str(source), "late", "refuted", room=())
    assert failed["failure"] == broken(2) and recalled(failed) == [1], failed
    assert failed["past"]["lasso"]["states"] == [{"n": 0}, {"n": 1}, {"n": 2}], failed
