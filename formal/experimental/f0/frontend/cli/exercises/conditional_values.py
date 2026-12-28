"""Only the chosen arm can return before the local binding."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def conditional_values(exercise: Exercise) -> None:
    source = exercise.home / "conditional_values.spock"
    source.write_text("""
fn coupon(n: Int) -> Result<Int, Int> {
    if n == 0 { Err(7) } else { Ok(n) }
}

fn charge(n: Int, apply: Bool) -> Result<Int, Int> {
    let discount = if apply { coupon(n)? + 1 / n } else { 0 };
    Ok(2 - discount)
}

fn units(n: Int) -> Option<Int> {
    if n == 0 { None } else { Some(n) }
}

fn quote(n: Int, free: Bool) -> Option<Int> {
    let total = if free { 0 } else { units(n)? + 1 / n };
    Some(total + 1)
}

fn either(n: Int) -> Result<Int, Int> {
    let amount = if n == 0 { coupon(1)? } else { coupon(n)? };
    Ok(amount + 1)
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 3 - self.n } }
    fn checked(self) -> Bool {
        let n = self.n;
        match (charge(n, true), charge(n, false), quote(n, true), quote(n, false), either(n)) {
            (Err(7), Ok(2), Some(1), None, Ok(2)) => n == 0,
            (Ok(net), Ok(2), Some(1), Some(total), Ok(k)) =>
                n > 0 && k == n + 1 && total + net == 3 && net >= 0,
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
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 3], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
