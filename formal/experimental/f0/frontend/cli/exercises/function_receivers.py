"""Pure calls can supply the same first argument with either spelling."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def function_receivers(exercise: Exercise) -> None:
    template = """
struct State { n: Int }

impl State {
    action init() -> State { State { n: 0 } }
    action toggle(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn lower(self, by: Int) -> Int { self.n - by }
    fn subtract(s: State, by: Int) -> Int { s.n - by }
    fn scalar(n: Int) -> Int { n }
    fn selected(self) -> Bool {
        let other = State { n: 3 - self.n };
        CALL >= 0
    }
}

model selected_ok {
    init = State::init;
    next = State::toggle;
    invariants = [State::selected];
}
model selected_bad { ..selected_ok; next = State::jump; }
"""
    for form, call in (("path", "State::lower(other, 2)"), ("dot", "other.subtract(2)")):
        path = f"function_{form}.spock"
        exercise.place(path, template.replace("CALL", call))
        entry = str(exercise.home / path)
        positive = exercise.report(entry, "selected_ok")
        negative = exercise.report(entry, "selected_bad")
        assert positive["outcome"] == dict(kind="ok"), positive
        assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
        assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

        exercise.run(entry, "selected_ok", "verified-full", room=())
        bad = exercise.run(entry, "selected_bad", "refuted", room=())
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # The reader must reject a wrong or missing receiver without relying on Rust.
    invalid = ("State::lower(1, 2)", "State::lower(other)", "other.subtract()", "other.scalar()")
    for i, call in enumerate(invalid):
        path = f"wrong_receiver_{i}.spock"
        exercise.place(path, template.replace("CALL", call))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model="selected_ok", consent=False, limit=10000))
        assert result["status"] == "unverified", (call, result)
