"""A generic function can bind a projection after a fallible callback."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def generic_try_bindings(exercise: Exercise) -> None:
    source = exercise.home / "generic_try_bindings.spock"
    source.write_text("""
struct Order { subtotal: Int, discount: Int }
type Reject = | EmptyCart | TooMuch;

fn checked_order(n: Int) -> Result<Order, Reject> {
    match n {
        0 => Err(EmptyCart),
        _ => Ok(Order { subtotal: 3, discount: n }),
    }
}

fn charge<T>(input: T, check: fn(T) -> Result<Order, Reject>) -> Result<Int, Reject> {
    let due = check(input)?.subtotal - 1;
    Ok(due)
}

fn lookup(n: Int) -> Option<(Int, Int)> {
    if n == 0 { None } else { Some((10, n)) }
}

fn quotient<T>(input: T, read: fn(T) -> Option<(Int, Int)>) -> Option<Int> {
    let divisor = read(input)?.1;
    Some(10 / divisor)
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 5 - self.n } }
    fn checked(self) -> Bool {
        match (charge(self.n, checked_order), quotient(self.n, lookup)) {
            (Err(EmptyCart), None) => self.n == 0,
            (Ok(total), Some(q)) => total == 2 && q > total,
            _ => false,
        }
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..valid; next = State::jump; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 5], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
