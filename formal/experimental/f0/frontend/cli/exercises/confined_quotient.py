"""Two steps to an answer, with more pending states than the product can hold."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def confined_quotient(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, within

    source = "confined_quotient.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State { any x in 0..257 { State { x } } }
    action advance(self) -> State {
        State { x: if self.x < 257 { self.x + 257 } else { 514 } }
    }
    action next(self) -> State { any { self.advance(), State { x: 515 } } }
    action stuck(self) -> State {
        if self.x == 513 { self } else { self.advance() }
    }
    fn admitted(self) -> Bool { self.x <= 514 }
    fn reply() -> Temporal {
        leads_to(fn(s: State) { s.x < 257 }, fn(s: State) { s.x == 514 })
    }
    fn first(self) -> Bool { self.x < 257 }
    fn done(self) -> Bool { self.x == 514 }
    fn conditions() -> Temporal {
        leads_to(State::first && !State::done, State::done && !State::first)
            && always((State::first && !State::done) ==> eventually(State::done && !State::first))
    }
    fn again() -> Temporal { always(eventually(State::first || State::done)) }
}
model answers {
    init = State::init;
    next = State::next;
    constraints = [State::admitted];
    fairness = [weakly_fair(State::advance)];
    properties = [State::reply];
}
model misses_last {
    ..answers;
    next = State::stuck;
    fairness = [weakly_fair(State::stuck)];
}
model formulas { ..answers; properties = [State::conditions, State::again]; }
model lost_visit { ..misses_last; properties = [State::again]; }
""")
    # The trigger vanishes halfway through each path. The 257 first steps
    # and 257 intermediate states still owe a reply, including on stutters.
    good = exercise.run(source, "answers", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(good) == [("live", True)] and not good["scope"]["omitted"], good
    bad = exercise.run(source, "misses_last", "refuted", cwd=exercise.home, room=())
    assert bad["confined"]["lasso"]["states"], bad

    formulas = exercise.run(source, "formulas", "verified-full-constrained", CONSENT, cwd=exercise.home, room=())
    assert within(formulas) == [("live live", True), ("live", True)] and not formulas["scope"]["omitted"], formulas
    # The initial visit does not suffice when a fair stutter can prevent a return.
    lost = exercise.run(source, "lost_visit", "refuted", cwd=exercise.home, room=())
    assert lost["confined"]["lasso"]["states"] == [dict(x=256), dict(x=513)], lost

    # Also exercise search directly, without the engine's counterexample.
    job = exercise.home / "quotient"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(source, cwd=exercise.home)))
    (job / "QuotientQ.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["answers", "misses_last", "lost_visit"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    let pair := { j with duties := j.duties ++ j.duties }
    let fits := fun n a => (groupedResponsesQ c vs pair n a).isSome
    if model == "answers" then
      -- Each copy needs three classes and three arcs (including two stutters).
      unless fits 6 6 && !fits 5 6 && !fits 6 5 do throw (.userError "shared budget")
      -- Distinct target values can hash alike. Preserve ordered successors
      -- and reject a missing target even if it shares a hash with a state.
      let plain := { c.strict with fairness := .none }
      let keys : List V := [.list [], .con 0 []]
      let some s := Linear.spaceOf plain keys (fun _ => keys) | throw (.userError "lost target")
      unless s.next == #[#[(0, 0), (1, 0), (0, 0)], #[(1, 0), (1, 0), (0, 0)]] do
        throw (.userError "distinct targets conflated")
      if (Linear.spaceOf plain [.list []] fun _ => [.con 0 []]).isSome then
        throw (.userError "missing target accepted")
    else if fits Select.searchable Select.arcs then throw (.userError "fair stutter")
""")
    check.compile_module(exercise.lean, exercise.lib, job, "QuotientQ")
