"""Resolve None against both a user variant and an option in the same predicate."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def none_patterns(exercise: Exercise) -> None:
    source = exercise.home / "none-patterns.spock"
    source.write_text("""
type Reply = | Ready | None;
struct State { r: Reply, o: Option<Int> }
impl State {
    action init() -> State { State { r: None, o: None } }
    action fill(self) -> State { State { r: Ready, o: Some(1) } }
    action miss(self) -> State { State { ..self, r: Ready } }
    fn aligned(self) -> Bool {
        let absent = match self.r { None => true, Ready => false };
        absent == match self.o { None => true, Some(_) => false }
    }
}
model aligned { init = State::init; next = State::fill; invariants = [State::aligned]; }
model missed { ..aligned; next = State::miss; }
""")
    path = str(source)
    assert exercise.report(path, "aligned")["outcome"] == {"kind": "ok"}
    exercise.run(path, "aligned", "verified-full", room=())
    bad = exercise.report(path, "missed")
    assert bad["outcome"] == {"kind": "invariant", "name": "State::aligned"}, bad
    result = exercise.run(path, "missed", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}} and result["states"] == 2, result
