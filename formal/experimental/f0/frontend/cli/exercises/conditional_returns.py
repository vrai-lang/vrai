"""Guarded validation and early returns in conditional function bodies."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def conditional_returns(exercise: Exercise) -> None:
    # Like order_pipeline, consume only successful totals in an action. The
    # error payload and both skipped divisions are independently observable.
    source = exercise.home / "conditional.spock"
    source.write_text("""
struct Order { units: Int }

fn validate(o: Order) -> Result<Int, Int> {
    match o {
        Order { units } if units == 0 => Err(17),
        Order { units } => Ok(units),
    }
}

fn total(o: Order) -> Result<Int, Int> {
    if o.units < 2 {
        let units = validate(o)?;
        Ok(6 / units)
    } else {
        Ok(o.units)
    }
}

fn present(n: Int) -> Option<Int> {
    if n == 0 { None } else { Some(n) }
}

fn lookup(n: Int) -> Option<Int> {
    if n == 6 { Some(4) } else if n == 2 {
        Some(present(n)?)
    } else {
        let value = present(n)?;
        Some(9 / value)
    }
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action charge(self, units: Int) -> State {
        require let Ok(due) = total(Order { units });
        State { n: due }
    }
    action next(self) -> State { any i in 0..3 { self.charge(i) } }
    action extra(self) -> State { any i in 0..4 { self.charge(i) } }
    fn amounts(self) -> Bool {
        match total(Order { units: self.n }) {
            Err(code) => self.n == 0 && code == 17,
            Ok(due) => due == 2 || due == 6,
        }
    }
    fn entries(self) -> Bool {
        match lookup(self.n) {
            None => self.n == 0,
            Some(v) => v == 4 || v == 2,
        }
    }
}
model valid { init = State::init; next = State::next; invariants = [State::amounts]; }
model invalid { ..valid; next = State::extra; }
model listed { ..valid; invariants = [State::entries]; }
model missing { ..listed; next = State::extra; }
""")
    for good, bad, predicate in (("valid", "invalid", "amounts"), ("listed", "missing", "entries")):
        assert exercise.report(str(source), good)["outcome"] == {"kind": "ok"}
        assert exercise.report(str(source), bad)["outcome"] == {
            "kind": "invariant", "name": "State::" + predicate,
        }
        exercise.run(str(source), good, "verified-full", room=())
        result = exercise.run(str(source), bad, "refuted", room=())
        assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
