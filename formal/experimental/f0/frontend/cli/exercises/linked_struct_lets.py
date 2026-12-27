"""Check struct bindings when the module linker renames the declared type."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def linked_struct_lets(exercise: Exercise) -> None:
    from exercise import SLOT

    folder = exercise.home / "linked_struct_lets"
    folder.mkdir()
    (folder / "bits.spock").write_text("struct Pair { left: Bool, right: Bool }\n")
    source = "linked_struct_lets/main.spock"
    (exercise.home / source).write_text("""
use bits;
struct State { pair: bits::Pair, seen: Bool }
impl State {
    action init() -> State {
        State { pair: bits::Pair { left: false, right: true }, seen: false }
    }
    action next(self) -> State {
        let bits::Pair { right, left } = self.pair;
        Self { ..self, seen: right && !left }
    }
    fn agrees(self) -> Bool {
        let State { pair, .. } = self;
        !self.seen || pair.right
    }
    fn unseen(self) -> Bool { !self.seen }
}
model copies { init = State::init; next = State::next; invariants = [State::agrees]; }
model stale { ..copies; invariants = [State::unseen]; }
""")
    path = str(exercise.home / source)
    assert exercise.report(path, "copies")["outcome"] == {"kind": "ok"}
    report = exercise.report(path, "stale")
    assert report["outcome"] == {"kind": "invariant", "name": "State::unseen"}, report
    good = exercise.run(source, "copies", "verified-full", cwd=exercise.home)
    bad = exercise.run(source, "stale", "refuted", cwd=exercise.home)
    assert good["states"] == bad["states"] == len(report["trace"]) == 2, (good, bad)
    assert bad["failure"] == SLOT, bad
