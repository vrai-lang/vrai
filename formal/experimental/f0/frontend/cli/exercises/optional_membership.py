"""A set supplies the type of a generic command probe."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def optional_membership(exercise: Exercise) -> None:
    source = exercise.home / "optional_membership.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn echo<T>(x: T) -> T { x }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let slots: Map<Int, Option<Int>> = {
            0 -> Some(7), 1 -> if self.n == 2 { None } else { Some(self.n) },
        };
        let seen = {slots[i] for i in 0..=1};
        let commands: Set<Option<Int>> = {None, Some(7)};
        let ids: Set<Nat> = {1, 2};
        missing() in commands && Some(7) in seen
            && !(echo(-1) in ids) && !(echo(7) in {})
            && !(missing() in seen)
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
