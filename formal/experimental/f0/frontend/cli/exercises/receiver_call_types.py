"""Generic results take their type from the parameter after the receiver."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def receiver_call_types(exercise: Exercise) -> None:
    source = exercise.home / "receiver_call_types.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
type Key;
struct State { store: Map<Key, Option<Int>>, written: Set<Key> }

impl State {
    action init() -> State {
        State { store: {k -> Some(7) for k: Key}, written: {} }
    }
    action write(self, k: Key, v: Option<Int>) -> State {
        Self { store: self.store.update(k, v), written: self.written | {k} }
    }
    action submit(previous: State, k: Key, v: Option<Int>) -> State {
        previous.write(k, v)
    }
    action remove(self) -> State {
        any k: Key {
            self.write(k, missing()),
            State::write(self, k, missing()),
            self.submit(k, missing()),
        }
    }
    action stale(self) -> State {
        any k: Key { self.write(k, Some(7)) }
    }
    fn cleared(self, k: Key, absent: Option<Int>) -> Bool {
        if k in self.written { self.store[k] == absent } else { self.store[k] == Some(7) }
    }
    fn checked(self) -> Bool {
        all k: Key { self.cleared(k, missing()) }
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
