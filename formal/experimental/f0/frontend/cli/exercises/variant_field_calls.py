"""Named variant fields supply the result types of generic calls."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


UNTYPED = """
fn missing<T>() -> Option<T> { None }
type Event = | NAME { val: Option<Int> } | Empty;
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { self }
    fn ok(self) -> Bool {
        let e = NAME { val: missing() };
        match e { Event::NAME { val: None } => true, _ => false }
    }
}
model m { init = State::init; next = State::next; invariants = [State::ok]; }
"""


def variant_field_calls(exercise: Exercise) -> None:
    source = exercise.home / "variant_field_calls.spock"
    source.write_text("""
fn missing<T>() -> Option<T> { None }

type Command = | Put(Int) | Get;
type Event = | Req { cmd: Command } | Ack { cmd: Option<Command>, val: Option<Int> };

fn observed(n: Int) -> Event {
    if n == 0 {
        Ack { val: missing(), cmd: missing() }
    } else {
        Event::Ack { cmd: missing(), val: if n == 1 { missing() } else { Some(n) } }
    }
}

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn checked(self) -> Bool {
        match observed(self.n) {
            Ack { cmd: None, val: None } => true,
            _ => false,
        }
    }
}

model empty { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..empty; next = State::jump; }
""")
    ok = exercise.report(str(source), "empty")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "empty", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    # Without an expected type, `Some` and `None` name no variant of the source, also with named fields.
    for name in ("Some", "None"):
        source.write_text(UNTYPED.replace("NAME", name))
        outcome = exercise.report(str(source), "m")["outcome"]
        assert outcome["kind"] == "error" and f"{name} needs a type" in outcome["message"], outcome
        refused = exercise.finite(dict(graph=exercise.graph(str(source)), model="m", consent=False, limit=10000))
        assert refused["status"] == "unverified" and "receipt" not in refused, (name, refused)
