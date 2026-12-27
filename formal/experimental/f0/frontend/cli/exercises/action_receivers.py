from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def action_receivers(exercise: Exercise) -> None:
    """A receiver occupies argument zero in either spelling of a concrete action call."""
    template = """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action lower(self, by: Int) -> State { State { n: self.n - by } }
    action subtract(s: State, by: Int) -> State { State { n: s.n - by } }
    action scalar(n: Int) -> State { State { n: n } }
    action next(self) -> State {
        let other = State { n: 3 - self.n };
        CALL
    }
    fn low(self) -> Bool { self.n >= 0 && self.n <= 1 }
}
model m { init = State::init; next = State::next; invariants = [State::low]; }
"""
    for form, call in [("path", "State::lower(other, {})"), ("dot", "other.subtract({})")]:
        for amount, status in [(2, "verified-full"), (1, "refuted")]:
            name = f"receiver-{form}-{amount}.spock"
            exercise.place(name, template.replace("CALL", call.format(amount)))
            source = str(exercise.home / name)
            ordinary = exercise.report(source, "m")
            if amount == 2:
                assert ordinary["outcome"] == dict(kind="ok") and ordinary["distinct"] == 2, ordinary
            else:
                assert ordinary["outcome"] == dict(kind="invariant", name="State::low"), ordinary
                assert [s["state"]["n"] for s in ordinary["trace"]] == [0, 2], ordinary
            result = exercise.run(source, "m", status, room=())
            if status == "refuted":
                assert result["failure"] == dict(predicateFalse=dict(slot=0)) and result["states"] == 2, result

    # Ask the reader directly so a Rust lowering error cannot mask an accepted call.
    invalid = ["State::lower(1, 2)", "State::lower(other)", "other.subtract()", "other.init()", "other.scalar()"]
    for i, call in enumerate(invalid):
        name = f"bad-receiver-{i}.spock"
        exercise.place(name, template.replace("CALL", call))
        graph = exercise.graph(name, exercise.home)
        result = exercise.finite(dict(graph=graph, model="m", consent=False, limit=10000))
        assert result["status"] == "unverified", (call, result)
