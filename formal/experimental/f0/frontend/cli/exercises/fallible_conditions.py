"""A failed condition returns before either branch computes a charge."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def fallible_conditions(exercise: Exercise) -> None:
    source = exercise.home / "fallible_conditions.spock"
    source.write_text("""
struct Order { subtotal: Int, discount: Int }
type Reject = | EmptyCart | TooMuch;

fn discounted(o: Order) -> Result<Bool, Reject> {
    match o {
        Order { subtotal, .. } if subtotal == 0 => Err(EmptyCart),
        Order { discount, .. } => Ok(discount > 0),
    }
}

fn charge(o: Order) -> Result<Int, Reject> {
    if discounted(o)? {
        Ok(10 / o.subtotal - o.discount)
    } else {
        Ok(10 / o.subtotal)
    }
}

fn coupon(n: Int) -> Option<Int> {
    if n == 0 { None } else { Some(n) }
}

fn apply(n: Int) -> Option<Int> {
    let due = if coupon(n)? > 0 { 10 / n - n } else { 0 };
    Some(due)
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 5 - self.n } }
    fn checked(self) -> Bool {
        let full = charge(Order { subtotal: 1, discount: 0 });
        let due = charge(Order { subtotal: self.n, discount: self.n });
        match (full, due, apply(self.n)) {
            (Ok(10), Err(EmptyCart), None) => self.n == 0,
            (Ok(10), Ok(x), Some(y)) => x == y && x >= 0,
            _ => false,
        }
    }
}

model validated { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..validated; next = State::jump; }
""")
    ok = exercise.report(str(source), "validated")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 5], fail
    exercise.run(str(source), "validated", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
