"""Link both the type and the bound state in a temporal predicate."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_predicate(exercise: Exercise) -> None:
    from exercise import broken

    folder = exercise.home / "predicate"
    folder.mkdir()
    (folder / "counter.spock").write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
}
fn bounded() -> Temporal { always(fn(s: State) -> Bool { s.n <= 1 }) }
""")
    source = folder / "check.spock"
    source.write_text("""
use counter;
model safe {
    init = counter::State::init;
    next = counter::State::next;
    properties = [counter::bounded];
}
model inferred { ..safe; properties = [always(fn(s) { s.n <= 1 })]; }
model unsafe {
    ..safe;
    properties = [always(fn(s: counter::State) -> Bool { s.n < 1 })];
}
""")
    ordinary = exercise.report(str(source), "unsafe")
    assert ordinary["outcome"] == {"kind": "invariant", "name": "property 1"}, ordinary
    for model in ("safe", "inferred"):
        good = exercise.report(str(source), model)
        assert good["outcome"] == {"kind": "ok"} and not good["unchecked"], good
        full = exercise.run(str(source), model, "verified-full", room=())
        prop, = full["temporal"]["properties"]
        assert (prop["position"], prop["index"], prop["open"]) == (2, 0, False), full
    failed = exercise.run(str(source), "unsafe", "refuted", room=())
    assert failed["failure"] == broken(2), failed
