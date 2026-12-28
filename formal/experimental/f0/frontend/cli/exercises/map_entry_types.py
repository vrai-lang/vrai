"""Map keys and values supply distinct types and retain earlier faults."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def map_entry_types(exercise: Exercise) -> None:
    source = exercise.home / "map_entry_types.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn echo<T>(x: T) -> T { x }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let log = {
            Some(true) -> Some(7),
            missing() -> missing(),
            Some(false) -> Some(self.n),
        };
        log[None] == None && log[Some(true)] == Some(7)
            && log[Some(false)] == Some(self.n) && log[Some(false)] != Some(2)
    }
    fn earlier(self) -> Bool {
        let log = { 1 -> Some(echo(1 / self.n)), 2 -> missing() };
        log[2] == None
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..valid; next = State::jump; }
model earlier { ..valid; invariants = [State::earlier]; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    fault = exercise.report(str(source), "earlier")
    assert fault["outcome"]["kind"] == "error" and fault["distinct"], fault
    result = exercise.run(str(source), "earlier", "refuted", room=())
    assert result["failure"] == {"predicateFault": {"slot": 0}} and result["states"] == 1, result
