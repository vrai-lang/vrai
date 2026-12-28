"""Annotated queues and sets supply their element types to generic operands."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def collection_operands(exercise: Exercise) -> None:
    source = exercise.home / "collection_operands.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn echo<T>(x: T) -> T { x }

fn pending(n: Int) -> Seq<Option<Int>> {
    [missing()] ++ [Some(n)] ++ [missing()]
}

fn seen(n: Int) -> Set<Option<Int>> {
    ({missing()} | {Some(n)}) - {missing()}
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn stored(self) -> Bool {
        let ids: Set<Nat> = {echo(-1), 1} - {self.n};
        1 in ids
    }
    fn checked(self) -> Bool {
        let empty: Set<Option<Int>> = seen(self.n) & {missing()};
        let ids: Set<Nat> = {echo(-1), 1} - {-1};
        pending(self.n) == [None, Some(self.n), None]
            && seen(self.n) == {Some(self.n)} && empty == {}
            && ids == {1} && !(Some(2) in seen(self.n))
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..valid; next = State::jump; }
model negative { ..valid; invariants = [State::stored]; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    fault = exercise.report(str(source), "negative")
    assert fault["outcome"]["kind"] == "error" and fault["distinct"], fault
    result = exercise.run(str(source), "negative", "refuted", room=())
    assert result["failure"] == {"predicateFault": {"slot": 0}} and result["states"] == 1, result
