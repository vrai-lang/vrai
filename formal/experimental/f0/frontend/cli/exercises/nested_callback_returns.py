"""Early return in a nested callback skips only its own continuation."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def nested_callback_returns(exercise: Exercise) -> None:
    source = exercise.home / "nested_callback_returns.spock"
    source.write_text("""
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }
fn validate(n: Int) -> Result<Int, Int> {
    if n == 0 { Err(7) } else { Ok(n) }
}
fn present(n: Int) -> Option<Int> {
    if n == 0 { None } else { Some(n) }
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        let gain = self.n;
        let readings = map_seq([0, 1], fn(v) -> Result<Int, Int> {
            let start: Result<Int, Int> = Ok(v);
            start.and_then(fn(x) -> Result<Int, Int> {
                let y = validate(x)? + 6 / x;
                Ok(y + gain)
            })
        });
        let sample = Some(gain).and_then(fn(x) -> Option<Int> {
            let d = present(x)? + 6 / x;
            Some(d)
        });
        match (readings[0], readings[1]) {
            (Err(code), Ok(value)) => code == 7 && value == 7 + gain && value <= 8
                && (if gain == 0 { sample == None } else { sample == Some(7) }),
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
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "excessive", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
