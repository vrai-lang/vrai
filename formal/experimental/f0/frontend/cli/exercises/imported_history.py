"""A history property can refer to predicates from another file."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def imported_history(exercise: Exercise) -> None:
    from exercise import broken, recalled

    folder = exercise.home / "history"
    folder.mkdir()
    (folder / "stages.spock").write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action advance(self) -> State { if self.n < 2 { State { n: self.n + 1 } } else { self } }
    action skip(self) -> State { State { n: 2 } }
    fn middle(self) -> Bool { self.n == 1 }
    fn done(self) -> Bool { self.n == 2 }
}
fn ordered() -> Temporal { always(State::done ==> once(State::middle)) }
""")
    source = folder / "entry.spock"
    source.write_text("""
use stages;
model ordered {
    init = stages::State::init;
    next = stages::State::advance;
    properties = [stages::ordered];
}
model shortcut { ..ordered; next = stages::State::skip; }
model inline {
    ..ordered;
    properties = [always(stages::State::done ==> since(stages::State::done, stages::State::middle))];
}
model shortcut_inline { ..inline; next = stages::State::skip; }
""")

    for good, bad, name in (("ordered", "shortcut", "stages::ordered"),
                            ("inline", "shortcut_inline", "property 1")):
        ordinary = exercise.report(str(source), good)
        assert ordinary["outcome"] == {"kind": "ok"} and not ordinary["unchecked"], ordinary
        engine = exercise.report(str(source), bad)
        assert engine["outcome"] == {"kind": "property", "name": name}, engine
        full = exercise.run(str(source), good, "verified-full", room=())
        assert recalled(full) == ["past"], full
        failed = exercise.run(str(source), bad, "refuted", room=())
        assert recalled(failed) == ["past"] and failed["failure"] == broken(2), failed
        assert failed["past"]["lasso"]["states"] == [{"n": 0}, {"n": 2}], failed
