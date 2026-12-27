"""Finite conjunctions of visits from the initial state."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def eventual_visits(exercise: Exercise) -> None:
    from exercise import broken

    source = "eventual_visits.spock"
    exercise.place(source, """
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action cycle(self) -> State { State { n: (self.n + 1) % 14 } }
    action short(self) -> State { State { n: (self.n + 1) % 13 } }
    fn visits() -> Temporal {
        all i in 6..14 { eventually(fn(s: State) { s.n == i }) }
    }
}
model complete {
    init = State::init;
    next = State::cycle;
    fairness = [weakly_fair(State::cycle)];
    properties = [State::visits];
}
model missing {
    ..complete;
    next = State::short;
    fairness = [weakly_fair(State::short)];
}
""")
    # Every target is false on the first six states. The whole product
    # needs a stutter for each of 255 nonempty sets of missed visits there.
    assert exercise.report(str(exercise.home / source), "complete")["outcome"] == {"kind": "ok"}
    assert exercise.report(str(exercise.home / source), "missing")["outcome"] == {
        "kind": "property", "name": "State::visits"}
    failed = exercise.run(source, "missing", "refuted", cwd=exercise.home, room=())
    assert failed["failure"] == broken(3) and failed["behavior"]["lasso"]["states"], failed
    full = exercise.run(source, "complete", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    assert full["receipt"]["statement"] == "BehaviorStatementV11.Claim", full
    assert [e["open"] for e in full["behavior"]["properties"]] == [False], full

    engine = exercise.exported(source, "complete", cwd=exercise.home)
    job, _ = exercise.job("eventual-visits", source, "complete", exercise.home, engine=engine)
    parts = json.loads((job / "temporal.json").read_bytes())["properties"]["3.0"]["proof"]
    assert len(parts) == 8 and sum(len(p["arcs"]) for p in parts) <= 1250, parts
