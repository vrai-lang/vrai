"""A generic callback in a temporal predicate captures the bound target."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def temporal_callbacks(exercise: Exercise) -> None:
    source = exercise.home / "temporal_callbacks.spock"
    source.write_text("""
fn map_seq<A, B>(xs: Seq<A>, f: fn(A) -> B) -> Seq<B> { xs.map(f) }

struct State { readings: Seq<Int> }
impl State {
    action init() -> State { State { readings: [0] } }
    action next(self) -> State { State { readings: map_seq(self.readings, fn(v) { 1 - v }) } }
    action skip(self) -> State { State { readings: map_seq(self.readings, fn(v) { 2 - v }) } }

    fn visits() -> Temporal {
        all target in 0..2 {
            always(eventually(fn(s: State) {
                let hits = map_seq(s.readings, fn(v) { v == target });
                hits.any(fn(hit) { hit })
            }))
        }
    }
}
model both {
    init = State::init;
    next = State::next;
    fairness = [weakly_fair(State::next)];
    properties = [State::visits];
}
model skipped {
    ..both;
    next = State::skip;
    fairness = [weakly_fair(State::skip)];
}
""")
    ok = exercise.report(str(source), "both")
    assert ok["outcome"] == {"kind": "ok"} and not ok["unchecked"], ok
    fail = exercise.report(str(source), "skipped")
    assert fail["outcome"] == {"kind": "property", "name": "State::visits"}, fail
    full = exercise.run(str(source), "both", "verified-full", room=())
    assert [p["open"] for p in full["behavior"]["properties"]] == [False], full
    bad = exercise.run(str(source), "skipped", "refuted", room=())
    assert bad["failure"] == {"propertyFalse": {"position": 3, "index": 0}}, bad
    assert bad["behavior"]["lasso"]["states"], bad
