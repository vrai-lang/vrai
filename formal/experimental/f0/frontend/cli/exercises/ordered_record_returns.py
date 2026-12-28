"""Evaluate computed fields and the spread base before later question marks."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def ordered_record_returns(exercise: Exercise) -> None:
    source = exercise.home / "ordered_record_returns.spock"
    source.write_text("""
struct Order { subtotal: Int, discount: Int, fee: Int }
type Reject = | EmptyCart | TooMuch;

fn amount(n: Int) -> Result<Int, Reject> {
    if n == 0 { Err(EmptyCart) } else { Ok(3) }
}

fn coupon(n: Int) -> Result<Int, Reject> {
    if n < 1 { Err(TooMuch) } else { Ok(n) }
}

fn due(n: Int) -> Result<Order, Reject> {
    let fee = 1;
    Ok(Order { fee, subtotal: amount(n)?, discount: coupon(n)? })
}

fn optional(n: Int) -> Option<Int> {
    if n == 0 { None } else { Some(n) }
}

fn base(n: Int) -> Order { Order { subtotal: 3, discount: 0, fee: 1 / n } }

fn update(n: Int) -> Option<Order> {
    Some(Order { ..base(n), discount: optional(n)? })
}

fn quote(n: Int) -> Option<Order> {
    Some(Order { fee: 1 / n, discount: optional(n)?, subtotal: 3 })
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 5 - self.n } }
    fn checked(self) -> Bool {
        match due(self.n) {
            Err(EmptyCart) => self.n == 0,
            Ok(order) => update(1) == quote(1) && order.discount == self.n
                && order.subtotal + order.fee >= order.discount,
            _ => false,
        }
    }
    fn spread(self) -> Bool { update(self.n).is_none() }
    fn earlier(self) -> Bool { quote(self.n).is_none() }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model excessive { ..valid; next = State::jump; }
model spread_fault { ..valid; invariants = [State::spread]; }
model field_fault { ..valid; invariants = [State::earlier]; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "excessive")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 5], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    # Returning None first would hide the fault in the preceding operand.
    for model in ("spread_fault", "field_fault"):
        fault = exercise.report(str(source), model)
        assert fault["outcome"]["kind"] == "error" and fault["distinct"], fault
        result = exercise.run(str(source), model, "refuted", room=())
        assert result["failure"] == {"predicateFault": {"slot": 0}} and result["states"] == 1, result
