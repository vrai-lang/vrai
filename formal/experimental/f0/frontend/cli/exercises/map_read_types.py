"""Map key types guide generic calls in lookups and removal."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def map_read_types(exercise: Exercise) -> None:
    source = exercise.home / "map_read_types.spock"
    source.write_text("""
fn vacant<T>(node: Int) -> (Int, Option<T>) { (node, None) }
fn missing<T>() -> Option<T> { None }
fn pick<T>(xs: Set<T>) -> T { xs.min() }
fn echo<T>(x: T) -> T { x }

struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action next(self) -> State { State { n: 1 - self.n } }
    action jump(self) -> State { State { n: 2 - self.n } }
    fn map_index(self) -> Bool {
        let slots: Map<Nat, Int> = {0 -> self.n};
        slots.contains_key(pick({}))
    }
    fn seq_index(self) -> Bool {
        let xs: Seq<Int> = [self.n];
        xs[pick({})] == self.n
    }
    fn text_index(self) -> Bool {
        let xs: String = "a";
        xs[pick({})] == 'a'
    }
    fn checked(self) -> Bool {
        let children: Map<(Int, Option<Int>), Option<Int>> = {
            (1, None) -> Some(self.n), (1, Some(4)) -> Some(8),
        };
        let remaining = children.remove(vacant(1));
        let slots: Map<Nat, Int> = {0 -> 3};
        !slots.contains_key(echo(-1)) && slots.remove(echo(-1)) == slots
            && children.contains_key((1, missing()))
            && children[vacant(1)] == Some(self.n)
            && !remaining.contains_key(vacant(1))
            && remaining[(1, Some(4))] == Some(8)
            && children[(1, missing())] != Some(2)
    }
}

model valid { init = State::init; next = State::next; invariants = [State::checked]; }
model stale { ..valid; next = State::jump; }
model natural { ..valid; invariants = [State::map_index]; }
model sequence { ..valid; invariants = [State::seq_index]; }
model text { ..valid; invariants = [State::text_index]; }
""")
    ok = exercise.report(str(source), "valid")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "stale")
    assert fail["outcome"] == {"kind": "invariant", "name": "State::checked"}, fail
    assert [step["state"]["n"] for step in fail["trace"]] == [0, 2], fail
    exercise.run(str(source), "valid", "verified-full", room=())
    result = exercise.run(str(source), "stale", "refuted", room=())
    assert result["failure"] == {"predicateFalse": {"slot": 0}}, result

    # Only the index determines T. Once specialized, the empty minimum
    # must fault before the lookup, just as in ordinary Spock.
    for model in ("natural", "sequence", "text"):
        outcome = exercise.report(str(source), model)["outcome"]
        assert (outcome["kind"], outcome.get("cause")) == ("error", "undefined"), outcome
        fault = exercise.run(str(source), model, "refuted", room=())
        assert fault["failure"] == {"predicateFault": {"slot": 0}} and fault["states"] == 1, fault
