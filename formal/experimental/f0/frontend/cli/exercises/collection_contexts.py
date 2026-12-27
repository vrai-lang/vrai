"""A reader queue determines the generic results stored by push and update."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def collection_contexts(exercise: Exercise) -> None:
    source = exercise.home / "queues.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }

type Reader;
struct State { consumed: Map<Reader, Seq<Option<Int>>> }
impl State {
    action init() -> State {
        State { consumed: {r -> [Some(7)] for r: Reader} }
    }
    action record(self, r: Reader) -> State {
        let q = self.consumed[r];
        require q.len() == 1;
        let marked = q.update(0, missing()).push(missing());
        Self { consumed: self.consumed.update(r, marked) }
    }
    action clear(self, r: Reader) -> State {
        Self { consumed: self.consumed.update(r, map_seq([1], fn(v) { None })) }
    }
    action next(self) -> State {
        any r: Reader { self.record(r), self.clear(r) }
    }
    action stale(self) -> State {
        any r: Reader {
            let q = self.consumed[r];
            require q.len() == 1;
            Self { consumed: self.consumed.update(r, q.push(missing())) }
        }
    }
    fn checked(self) -> Bool {
        all r: Reader {
            let q = self.consumed[r];
            q == [Some(7)] || q == [None] || q == [None, None]
        }
    }
}
model recorded {
    type Reader = {a, b};
    init = State::init;
    next = State::next;
    invariants = [State::checked];
}
model stale { ..recorded; next = State::stale; deadlock = false; }
""")
    ok = exercise.report(str(source), "recorded")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert len(fail["trace"]) == 2, fail
    exercise.run(str(source), "recorded", "verified-full", room=())
    bad = exercise.run(str(source), "stale", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}}, bad
