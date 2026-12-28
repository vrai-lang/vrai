"""A constrained trigger obliges every later state, including the trigger itself."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def persistence_predicates(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, broken, within

    source = "persistence_predicates.spock"
    exercise.place(source, """
struct State { x: Int }
impl State {
    action init() -> State {
        any x in 0..513 { require x == 0 || x > 3; State { x } }
    }
    action advance(self) -> State {
        if self.x < 3 { State { x: self.x + 1 } } else { self }
    }
    action next(self) -> State { any { self.advance(), State { x: 513 } } }
    action skip(self) -> State {
        any { self.next(), { require self.x == 2; State { x: 4 } } }
    }
    fn admitted(self) -> Bool { self.x < 513 }
    fn early(self) -> Bool { self.x < 2 }
    fn zero(self) -> Bool { self.x == 0 }
    fn one(self) -> Bool { self.x == 1 }
    fn later(self) -> Bool { self.x == 2 || self.x == 3 }
    fn stays() -> Temporal {
        always((State::early && !State::zero) ==> always(State::one || State::later))
    }
    fn delayed() -> Temporal {
        always((State::early && !State::zero) ==> always(State::later))
    }
    fn nested() -> Temporal {
        always(State::one ==> always(!always(State::zero)))
    }
}
model kept {
    init = State::init;
    next = State::next;
    constraints = [State::admitted];
    properties = [State::stays];
}
model lost { ..kept; next = State::skip; }
model late { ..kept; properties = [State::delayed]; }
model temporal_goal { ..kept; properties = [State::nested]; }
""")
    # Check the search itself even when Rust already supplied a failing lasso.
    job = exercise.home / "persistence_predicates"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(source, exercise.home)))
    (job / "Persistence.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["kept", "lost", "late", "temporal_goal"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    unless vs.length == 513 do throw (.userError "wrong admitted closure")
    let search := fun n => responsesQ c vs j n Select.arcs
    if model == "kept" then
      -- Only 1, 2 and 3 are owed. The raw exit to 513 is outside the constraint.
      if let .error e := search 3 then throw (.userError s!"persistence: {e}")
      if (search 2).isOk then throw (.userError "missing a pending state")
    else if (search Select.searchable).isOk then throw (.userError s!"accepted {model}")
""")
    try:
        check.compile_module(exercise.lean, exercise.lib, job, "Persistence")
    except check.Refusal as err:
        raise AssertionError((job / "Persistence.log").read_text()) from err

    for model, prop in [("kept", None), ("lost", "stays"), ("late", "delayed")]:
        report = exercise.report(str(exercise.home / source), model)
        want = {"kind": "ok"} if prop is None else {"kind": "property", "name": f"State::{prop}"}
        assert report["outcome"] == want and not report["unchecked"], report
        status = "verified-full-constrained" if prop is None else "refuted"
        result = exercise.run(source, model, status, CONSENT, cwd=exercise.home, room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "ConfinedStatementV11.Claim", result
        if prop is None:
            assert within(result) == [("live", True)] and not result["scope"]["omitted"], result
            exercise.tampered("different successor", f"result = {result!r}", "stale receipt",
                              source, "lost", cwd=exercise.home)
        else:
            assert result["failure"] == broken(3), result
            path = [s["x"] for s in result["confined"]["lasso"]["states"]]
            expected = [0, 1, 2, 4] if model == "lost" else [0, 1]
            assert path[:len(expected)] == expected, path
