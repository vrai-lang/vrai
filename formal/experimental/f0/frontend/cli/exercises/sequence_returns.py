"""Early returns in a sequence callback stay local to one application."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def sequence_returns(exercise: Exercise) -> None:
    source = exercise.home / "sequence_returns.spock"
    source.write_text("""
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }

fn validate(x: Int) -> Result<Int, Int> {
    if x == 0 { Err(7) } else { Ok(x) }
}

fn present(x: Int) -> Option<Int> {
    if x == 0 { None } else { Some(x) }
}

struct State { gain: Int }
impl State {
    action init() -> State { State { gain: 0 } }
    action next(self) -> State { State { gain: 1 - self.gain } }
    action jump(self) -> State { State { gain: 2 - self.gain } }

    fn checked(self) -> Bool {
        let g = self.gain + 6;
        let readings = map_seq([0, 1], fn(v) -> Result<Int, Int> {
            let d = validate(v)?;
            Ok(g / d)
        });
        match (readings[0], readings[1]) {
            (Err(code), Ok(y)) => code == 7 && y == g && y <= 7,
            _ => false,
        }
    }

    fn computed(self) -> Bool {
        let readings = [0, 1].map(fn(v) -> Result<Int, Int> {
            let scaled = validate(v)? + 6 / v;
            Ok(scaled + self.gain)
        });
        match (readings[0], readings[1]) {
            (Err(7), Ok(y)) => y == 7 + self.gain && y <= 8,
            _ => false,
        }
    }

    fn available(self) -> Bool {
        let g = self.gain + 6;
        let readings = [0, 1].map(fn(v) -> Option<Int> {
            let d = present(v)?;
            Some(g / d)
        });
        readings == [None, Some(g)] && readings != [None, Some(8)]
    }
}

model checked { init = State::init; next = State::next; invariants = [State::checked]; }
model over_limit { ..checked; next = State::jump; }
model available { ..checked; invariants = [State::available]; }
model excessive { ..available; next = State::jump; }
model computed { ..checked; invariants = [State::computed]; }
model too_large { ..computed; next = State::jump; }
""")
    # Zero must skip the division. The next element must still use the captured gain.
    for good, bad in (("computed", "too_large"), ("checked", "over_limit"), ("available", "excessive")):
        ok = exercise.report(str(source), good)
        assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
        fail = exercise.report(str(source), bad)
        assert fail["outcome"] == {"kind": "invariant", "name": "State::" + good}, fail
        assert [step["state"]["gain"] for step in fail["trace"]] == [0, 2], fail
        exercise.run(str(source), good, "verified-full", room=())
        result = exercise.run(str(source), bad, "refuted", room=())
        assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
