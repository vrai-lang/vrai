"""A finite family of recurring visits without a separate response property."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def recurring_visits(exercise: Exercise) -> None:
    from exercise import broken

    source = "recurring_visits.spock"
    exercise.place(source, """
struct State { phase: Int, tag: Int }
impl State {
    action init() -> State { State { phase: 0, tag: 0 } }
    action tick(self) -> State {
        any t in 0..7 { State { phase: (self.phase + 1) % 7, tag: t } }
    }
    action skip(self) -> State {
        any t in 0..7 { State { phase: (self.phase + 1) % 6, tag: t } }
    }
    action starts() -> State { any t in 0..80 { State { phase: 0, tag: t } } }
    action wide(self) -> State { Self { ..self, phase: (self.phase + 1) % 7 } }
    fn faulty() -> Temporal {
        all i in 0..7 { always(eventually(fn(s: State) { s.phase == i && 1 / (s.tag - 5) <= 1 })) }
    }
    fn visits() -> Temporal {
        all i in 0..7 { always(eventually(fn(s: State) { s.phase == i })) }
    }
}
model clock {
    init = State::init;
    next = State::tick;
    fairness = [weakly_fair(State::tick)];
    properties = [State::visits];
}
model hidden { ..clock; properties = [State::faulty]; }
model large { ..clock; init = State::starts; next = State::wide; fairness = [weakly_fair(State::wide)]; }
model misses_last {
    ..clock;
    next = State::skip;
    fairness = [weakly_fair(State::skip)];
}
""")
    assert exercise.report(str(exercise.home / source), "clock")["outcome"] == {"kind": "ok"}
    assert exercise.report(str(exercise.home / source), "misses_last")["outcome"] == {
        "kind": "property", "name": "State::visits"}
    bad = exercise.run(source, "misses_last", "refuted", cwd=exercise.home, room=())
    assert bad["failure"] == broken(3), bad
    loop = bad["behavior"]["lasso"]
    assert {s["phase"] for s in loop["states"][loop["back"]:]} == set(range(6)), loop

    # Seven tags lead to the same next phase. Even ignoring stutters,
    # the five phase transitions avoiding each target need 7 * 5 * 7 * 7 arcs.
    good = exercise.run(source, "clock", "verified-full", cwd=exercise.home, room=(), keep_receipt=True)
    assert good["receipt"]["statement"] == "BehaviorStatementV11.Claim", good
    assert [p["open"] for p in good["behavior"]["properties"]] == [False], good
    engine = exercise.exported(source, "clock", cwd=exercise.home)
    assert len(engine["certificate"]["nodes"]) == 49, engine
    job, _ = exercise.job("recurring-visits", source, "clock", exercise.home, engine=engine)
    proof = json.loads((job / "temporal.json").read_bytes())["properties"]["3.0"]["proof"]
    assert len(proof["suffixes"]) == 7, proof

    # Tag 5 is hidden by grouping on phase. A good answer for the same
    # graph cannot stand in for evaluating the predicate at that tag.
    fault = exercise.report(str(exercise.home / source), "hidden")["outcome"]
    assert fault["kind"] == "error" and "division by zero" in fault["message"], fault
    request = exercise.sent(source, "clock", cwd=exercise.home)
    exercise.withhold_temporal(dict(request, model="hidden"), 49)

    # The larger clock has 560 states and only recurring goals.
    assert exercise.report(str(exercise.home / source), "large")["outcome"] == {"kind": "ok"}
    wide = exercise.sent(source, "large", cwd=exercise.home)
    assert len(wide["engine"]["certificate"]["nodes"]) == 560
    result = exercise.finite(wide)
    assert result["status"] == "verified-full" and result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
    assert [p["open"] for p in result["behavior"]["properties"]] == [False], result
