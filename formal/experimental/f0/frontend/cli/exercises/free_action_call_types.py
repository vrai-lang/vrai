"""A free action supplies the declared type of a generic argument."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def free_action_call_types(exercise: Exercise) -> None:
    source = exercise.home / "free_action_call_types.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
type Key;
struct State { store: Map<Key, Option<Int>>, written: Set<Key> }

action write(previous: State, k: Key, v: Option<Int>) -> State {
    State { store: previous.store.update(k, v), written: previous.written | {k} }
}

impl State {
    action init() -> State {
        State { store: {k -> Some(7) for k: Key}, written: {} }
    }
    action remove(self) -> State {
        any k: Key { write(self, k, missing()) }
    }
    action stale(self) -> State {
        any k: Key { write(self, k, Some(7)) }
    }
    fn checked(self) -> Bool {
        all k: Key { (k in self.written) == (self.store[k] == None) }
    }
}

model removed {
    type Key = {a, b};
    init = State::init;
    next = State::remove;
    invariants = [State::checked];
}
model stale { ..removed; next = State::stale; }
""")
    ok = exercise.report(str(source), "removed")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert len(fail["trace"]) == 2, fail
    exercise.run(str(source), "removed", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
