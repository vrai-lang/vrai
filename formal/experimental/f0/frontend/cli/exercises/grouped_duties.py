"""Local duties still apply when too many states owe a response."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def grouped_duties(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, broken, within

    source = "grouped_duties.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State { any x in 0..513 { State { x } } }
    action starts() -> State { any x in 0..515 { State { x } } }
    action finish(self) -> State { State { x: 513 } }
    action next(self) -> State { any { self.finish(), State { x: 514 } } }
    fn pending(self) -> Bool { self.x < 513 }
    fn done(self) -> Bool { self.x == 513 }
    fn admitted(self) -> Bool { self.x <= 513 }
    fn bounded(self) -> Bool { self.x <= 514 }
    fn up(self, after: State) -> Bool { after.x > self.x }
    fn stays(self, after: State) -> Bool { after.x <= 513 }
    fn reply() -> Temporal { leads_to(State::pending, State::done) }
    fn duties() -> Temporal {
        State::pending && State::reply() && always(State::bounded) && always(State::up)
            && always(eventually(State::done))
    }
    fn starts_inside() -> Temporal { State::admitted && State::reply() }
    fn bad_start() -> Temporal { State::done && State::reply() }
    fn bad_exit() -> Temporal { State::reply() && always(State::admitted) }
    fn bad_step() -> Temporal { always(State::stays) && State::reply() }
}
model together {
    init = State::init;
    next = State::next;
    constraints = [State::admitted];
    fairness = [weakly_fair(State::finish)];
    properties = [State::duties];
}
model wrong_start { ..together; properties = [State::bad_start]; }
model wrong_exit { ..together; properties = [State::bad_exit]; }
model wrong_step { ..together; properties = [State::bad_step]; }
model stalled { ..together; fairness = []; }
model extra { ..together; init = State::starts; next = State::finish; properties = [State::reply]; }
model start_outside { ..extra; properties = [State::starts_inside]; }
model invariant_outside { ..extra; properties = [State::bad_exit]; }
""")
    path = str(exercise.home / source)
    assert exercise.report(path, "together")["outcome"] == {"kind": "ok"}
    good = exercise.run(source, "together", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(good) == [("initial live invariant step live", True)], good
    assert not good["scope"]["omitted"], good

    # State 514 is excluded from the graph but the incoming step and its
    # target must still satisfy the local duties.
    for model, kind, prop in (("wrong_start", "property", "bad_start"),
                              ("wrong_exit", "invariant", "bad_exit"),
                              ("wrong_step", "step_property", "bad_step"),
                              ("stalled", "property", "duties")):
        outcome = exercise.report(path, model)["outcome"]
        assert outcome == {"kind": kind, "name": f"State::{prop}"}, outcome
        bad = exercise.run(source, model, "refuted", CONSENT, cwd=exercise.home, room=())
        assert bad["failure"] == broken(4), bad
        if model == "stalled":
            assert all(s["x"] < 513 for s in bad["confined"]["lasso"]["states"]), bad
        elif model == "wrong_start":
            assert len(bad["confined"]["trace"]) == 1, bad
        else:
            assert bad["confined"]["trace"][-1] == {"x": 514}, bad

    # Only init can produce 514 here. Reuse the good closure so the engine's
    # one-state counterexample cannot short-circuit the grouped search.
    extra = exercise.sent(source, "extra", cwd=exercise.home)
    assert exercise.finite(extra)["status"] == "verified-full-constrained"
    for model in ("start_outside", "invariant_outside"):
        failed = exercise.run(source, model, "refuted", CONSENT, cwd=exercise.home, room=())
        assert failed["failure"] == broken(4) and failed["confined"]["trace"] == [{"x": 514}], failed
        exercise.withhold_temporal(dict(extra, model=model), 514)

    # The driver tries traces first on failure. Ask the grouped search
    # directly too, as though the engine had reported that each held.
    job = exercise.home / "grouped_duties"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(source, exercise.home)))
    (job / "GroupedDuties.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["together", "wrong_start", "wrong_exit", "wrong_step", "stalled",
                "extra", "start_outside", "invariant_outside"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    let found := groupedResponsesQ c vs j Select.searchable Select.arcs
    unless found.isSome == (model == "together" || model == "extra") do throw (.userError model)
""")
    check.compile_module(exercise.lean, exercise.lib, job, "GroupedDuties")
