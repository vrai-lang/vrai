"""Match arms share their result type while retaining their own pattern bindings."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def guarded_result_types(exercise: Exercise) -> None:
    source = exercise.home / "guarded_result_types.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }
struct Order { subtotal: Int, charge: Result<Option<Int>, Bool> }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let order = Order { subtotal: self.n, charge: Ok(Some(4 - self.n)) };
        let charge = false;
        let receipt = match order {
            Order { subtotal,.. } if subtotal == 0 => Ok(missing()),
            Order { charge,.. } => charge,
        };
        let note = match receipt {
            Ok(item) => item,
            Err(_) => missing(),
        };
        !charge && (if self.n == 0 { note == None } else { note == Some(3) })
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..valid; next = State::jump; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
