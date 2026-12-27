"""One-state conditions in two spellings of a constrained response."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def reply_predicates(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, within

    source = "reply_predicates.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State { any x in 0..513 { State { x } } }
    action advance(self) -> State { require self.x < 2; State { x: self.x + 1 } }
    action first(self) -> State { require self.x == 0; self.advance() }
    action next(self) -> State { any { self.advance(), State { x: 513 } } }
    fn inside(self) -> Bool { self.x < 513 }
    fn low(self) -> Bool { self.x < 2 }
    fn one(self) -> Bool { self.x == 1 }
    fn two(self) -> Bool { self.x == 2 }
    fn reply() -> Temporal {
        leads_to(State::low && !State::one, (State::one || State::two) && !State::one)
    }
    fn expanded() -> Temporal {
        always((State::low && !State::one) ==> eventually((State::one || State::two) && !State::one))
    }
    fn nested() -> Temporal { leads_to(State::low, always(State::one)) }
}
model both {
    init = State::init;
    next = State::next;
    constraints = [State::inside];
    fairness = [weakly_fair(State::advance)];
    properties = [State::reply, State::expanded];
}
model forgotten { ..both; fairness = [weakly_fair(State::first)]; properties = [State::reply]; }
model nested { ..both; properties = [State::nested]; }
""")
    good = exercise.run(source, "both", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(good) == [("live", True), ("live", True)] and not good["scope"]["omitted"], good
    bad = exercise.run(source, "forgotten", "refuted", CONSENT, cwd=exercise.home, room=())
    assert bad["confined"]["lasso"]["states"] == [dict(x=0), dict(x=1)], bad

    # Show that the search keeps the obligation at 1 when the trigger
    # disappears. It must also decline a temporal operand.
    job = exercise.home / "conditions"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(source, exercise.home)))
    (job / "Conditions.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["both", "forgotten", "nested"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    if c.judged.isEmpty then throw (.userError model)
    for j in c.judged do
      let fits := fun n => (responsesQ c vs j n Select.arcs).isOk
      if model == "both" then
        unless fits 2 && !fits 1 do throw (.userError model)
      else if fits Select.searchable then throw (.userError model)
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Conditions")
