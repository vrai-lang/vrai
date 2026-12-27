"""Constructor parameters supply types for nested generic calls."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def constructor_calls(exercise: Exercise) -> None:
    source = exercise.home / "constructor_calls.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }

type Reply = | Empty | Values(Option<Int>, Seq<Option<Bool>>);

fn lookup(n: Int) -> Option<Option<Int>> {
    if n < 2 { Some(missing()) } else { Some(Some(n)) }
}

fn validate(n: Int) -> Result<Option<Int>, Option<Bool>> {
    if n == 0 { Ok(missing()) } else { Err(missing()) }
}

fn batch() -> Reply {
    Reply::Values(missing(), map_seq([1, 2], fn(x) { None }))
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }

    fn checked(self) -> Bool {
        match (lookup(self.n), validate(self.n), batch()) {
            (Some(None), Ok(None), Values(None, flags)) => self.n == 0 && flags == [None, None],
            (Some(None), Err(None), Values(None, flags)) => self.n != 0 && flags == [None, None],
            _ => false,
        }
    }
}

model replies { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..replies; next = State::jump; }
""")
    ok = exercise.report(str(source), "replies")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "replies", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
