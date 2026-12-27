"""Keep local duties in a large constrained reply, including excluded starts and exits."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def mixed_replies(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, within

    source = "mixed_replies.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State { any x in 0..514 { State { x } } }
    action reply(self) -> State { require self.x == 0; State { x: 1 } }
    action leave(self) -> State { State { x: 514 } }
    action next(self) -> State { any { self.reply(), self.leave() } }
    fn inside(self) -> Bool { self.x < 513 }
    fn start(self) -> Bool { self.x < 514 }
    fn bounded(self) -> Bool { self.x <= 514 }
    fn up(self, next: State) -> Bool { self.x < next.x }
    fn stays(self, next: State) -> Bool { next.x < 513 }
    fn zero(self) -> Bool { self.x == 0 }
    fn one(self) -> Bool { self.x == 1 }
    fn responds() -> Temporal { leads_to(State::zero, State::one) }
    fn mixed() -> Temporal {
        State::start && State::responds() && always(State::bounded)
            && always(State::up) && leads_to(State::one, State::one)
    }
    fn bad_start() -> Temporal { State::inside && State::responds() }
    fn bad_target() -> Temporal { State::responds() && always(State::start) }
    fn bad_step() -> Temporal { always(State::stays) && State::responds() }
}
model together {
    init = State::init;
    next = State::next;
    constraints = [State::inside];
    fairness = [weakly_fair(State::reply)];
    properties = [State::mixed];
}
model start { ..together; properties = [State::bad_start]; }
model target { ..together; properties = [State::bad_target]; }
model step_out { ..together; properties = [State::bad_step]; }
model wait { ..together; fairness = []; }
""")

    def run(model: str, status: str) -> dict:
        return exercise.run(source, model, status, CONSENT, cwd=exercise.home, room=())

    good = run("together", "verified-full-constrained")
    assert within(good) == [("initial live invariant step live", True)], good
    assert not good["scope"]["omitted"], good
    for model, trace in [("start", [513]), ("target", [0, 514]), ("step_out", [0, 514])]:
        bad = run(model, "refuted")
        assert bad["confined"]["trace"] == [dict(x=x) for x in trace], bad
    stalled = run("wait", "refuted")
    assert stalled["confined"]["lasso"]["states"] == [dict(x=0)], stalled

    # The driver takes the counterexample path for these. Also try giving
    # the sliced checker just the valid reply product for each false property.
    job = exercise.home / "mixed"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(source, exercise.home)))
    (job / "Mixed.lean").write_text("""
import Select
import V11ConfinedFast
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["together", "start", "target", "step_out"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    let live := { j with duties := j.duties.filter (·.matter == .live) }
    let .ok ds := responsesQ c vs live Select.searchable Select.arcs | throw (.userError model)
    let checked := SuffixQ.graphs c j j.duties ds && vs.all fun v => SuffixQ.rows c j v j.duties ds
    unless checked == (model == "together") do throw (.userError model)
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Mixed")
