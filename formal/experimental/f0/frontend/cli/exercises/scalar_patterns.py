"""A pattern on an integer can bind a name that also names a variant elsewhere."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def scalar_patterns(exercise: Exercise) -> None:
    template = """
type Flag = off | On;

struct State { n: Int }

impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }

    fn selected(self) -> Bool {
        let flag = match On { off => false, On => true };
        match self.n { NAME => flag && NAME <= 1 }
    }
}

model selected_ok {
    init = State::init;
    next = State::toggle;
    invariants = [State::selected];
}
model selected_bad { ..selected_ok; next = State::jump; }
"""
    for name in ("Count", "off"):
        path = f"match_{name}.spock"
        exercise.place(path, template.replace("NAME", name))
        entry = str(exercise.home / path)
        positive = exercise.report(entry, "selected_ok")
        negative = exercise.report(entry, "selected_bad")
        assert positive["outcome"] == dict(kind="ok"), positive
        assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
        assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative
        exercise.run(entry, "selected_ok", "verified-full", room=())
        bad = exercise.run(entry, "selected_bad", "refuted", room=())
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # Use a constant body so an unresolved variable cannot account for the refusal.
    for i, name in enumerate(("On", "Flag::off")):
        path = f"wrong_constructor_{i}.spock"
        exercise.place(path, template.replace("flag && NAME <= 1", "true").replace("NAME", name))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model="selected_ok", consent=False, limit=10000))
        assert result["status"] == "unverified" and "constructor" in result["reason"], result
