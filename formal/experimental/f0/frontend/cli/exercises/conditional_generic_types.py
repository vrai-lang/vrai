"""Conditional arms can supply types in either direction without evaluating the other block."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def conditional_generic_types(exercise: Exercise) -> None:
    source = exercise.home / "conditional_generic_types.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
struct Lease { node: Int, counter: Int }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let lease = false;
        let active = if self.n > 0 {
            let lease = Lease { node: 4 / self.n, counter: self.n };
            Some(lease)
        } else { missing() };
        let reply = if self.n == 0 { Ok(missing()) } else {
            let issued: Result<Option<Lease>, Int> = Ok(active);
            issued
        };
        !lease && (match reply {
            Ok(None) => self.n == 0,
            Ok(Some(l)) => l.counter == self.n && l.node == 4,
            _ => false,
        })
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
