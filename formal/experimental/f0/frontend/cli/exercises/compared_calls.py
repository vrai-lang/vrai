"""A typed comparison operand supplies a generic result on either side."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def compared_calls(exercise: Exercise) -> None:
    source = exercise.home / "compared_calls.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
fn echo<T>(x: T) -> T { x }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let last_of: Map<Int, Option<Int>> = {
            0 -> None, 1 -> if self.n == 2 { None } else { Some(self.n) },
        };
        let leaf: Result<Option<Int>, Bool> = Ok(last_of[0]);
        let height: Nat = 1;
        all i in 0..=1 {
            (i == 0 || last_of[i] != missing()) && (i != 0 || last_of[i] == missing())
        } && Ok(missing()) == leaf && height != echo(-1)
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
