"""Safety of two-state predicates written in properties."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def step_safety(exercise: Exercise) -> None:
    from exercise import CONSENT, broken

    pair = "ci/language_pairs/last/two_state.spock"
    for model, kind in [("unit_steps_ok", "ok"), ("unit_steps_bad", "step_property")]:
        report = exercise.report(pair, model)
        assert report["outcome"]["kind"] == kind and not report["unchecked"], report
        status = "verified-full" if kind == "ok" else "refuted"
        result = exercise.run(pair, model, status, CONSENT, room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
        assert not result.get("scope", {}).get("omitted"), result
        if kind == "step_property":
            assert result["failure"] == broken(2), result
            states = result["behavior"]["lasso"]["states"]
            assert states[:2] == [dict(n=0), dict(n=2)], result

    source = exercise.home / "departures.spock"
    source.write_text("""
struct State { n: Int }
impl State {
    action init() -> State { State { n: 0 } }
    action cycle(self) -> State { any { self, State { n: (self.n + 1) % 3 } } }
    action split(self) -> State { any { State { n: 1 }, State { n: 2 } } }
    fn forward(s: State, t: State) -> Bool { t.n == (s.n + 1) % 3 }
    fn advances() -> Temporal { always(State::forward) }
    fn avoids_two() -> Temporal { always(fn(s: State, t: State) { t.n != 2 }) }
    fn returns() -> Temporal { always(fn(s: State, t: State) { t.n != 0 }) }
}
model cycle_ok {
    init = State::init;
    next = State::cycle;
    properties = [State::advances];
}
model last_bad { ..cycle_ok; properties = [State::returns]; }
model mixed { ..cycle_ok; next = State::split; }
model interior { ..cycle_ok; properties = [State::avoids_two]; }
""")
    # Explicit stutters satisfy always even though forward(s, s) is false.
    for model in ("cycle_ok", "last_bad", "mixed", "interior"):
        report = exercise.report(str(source), model)
        kind = "ok" if model == "cycle_ok" else "step_property"
        assert report["outcome"]["kind"] == kind and not report["unchecked"], report
    exercise.run(str(source), "cycle_ok", "verified-full", room=())
    last = exercise.run(str(source), "last_bad", "refuted", room=())
    assert last["failure"] == broken(2), last
    # Neither a choice of good and bad exits nor a bad exit inside the
    # noninitial region can be identified by this change of region.
    for model in ("mixed", "interior"):
        exercise.run(str(source), model, "unverified", room=())
