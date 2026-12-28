"""Types within a collection resolve generic calls without changing item order."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def sibling_collection_calls(exercise: Exercise) -> None:
    source = exercise.home / "sibling_collection_calls.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn echo<T>(x: T) -> T { x }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let item: Result<Option<Int>, Bool> = Ok(Some(self.n));
        let replies = [Ok(missing()), item, Ok(missing())];
        let pending = [None, Option::Some(self.n), missing()];
        let seen = {Some(self.n), missing()};
        let slot: Nat = 1;
        let slots = [slot, echo(-1)];
        replies == [Ok(None), item, Ok(None)]
            && pending == [None, Some(self.n), None]
            && seen == {None, Some(self.n)} && slots[1] == -1
            && !(Some(2) in seen)
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..valid; next = State::jump; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    # With no independent sibling there is no type to propagate. A
    # concrete sibling must not make a contradictory element well typed.
    for name, items, ordinary, reason in (
        ("unresolved", "[Ok(missing()), Ok(missing())]", "Ok needs", "cannot infer type parameter T for missing"),
        ("mismatched", "[Ok(echo(true)), item]", "expected `Option<Int>`", "type parameter T matched two types"),
    ):
        path = exercise.mutate(name + ".spock", str(source),
                               ("[Ok(missing()), item, Ok(missing())]", items))
        refused = exercise.run(path, "valid", "unverified", cwd=exercise.home, room=())
        assert "engine refused" in refused["reason"] and ordinary in refused["reason"], refused
        raw = exercise.finite(dict(graph=exercise.graph(path, exercise.home), model="valid", consent=True, limit=100))
        assert raw["status"] == "unverified" and reason in raw["reason"], raw
