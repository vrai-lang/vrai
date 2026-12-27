"""Selected responses above the full-product limit."""

from __future__ import annotations

import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def pending_responses(exercise: Exercise) -> None:
    import check
    from exercise import CONSENT, within

    controls = "formal/experimental/f0/frontend/v11_response/controls.spock"
    # Exercise the proposer even for models where the engine supplies a lasso first.
    job = exercise.home / "pending"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(controls)))
    (job / "Pending.lean").write_text("""
import Select
open F0.V11 F0.V11.Search
#eval show IO Unit from do
  let g ← graphFile "graph.json"
  for model in ["strong", "weak", "forgotten", "last", "exit_only"] do
    let .ok c := readQ g model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    let accepted := fun nodes arcs => (responsesQ c vs j nodes arcs).isOk
    if model == "strong" then
      -- Three duties with two waiting states each. Each state can flip or stutter.
      unless accepted 6 12 && !accepted 5 12 && !accepted 6 11 do throw (.userError "joint budgets")
    else if model == "exit_only" then
      unless (routesQ Select.searchable Select.arcs c vs).isNone do throw (.userError model)
    else if accepted Select.searchable Select.arcs then throw (.userError model)
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Pending")

    # Enlarge the admitted set without enlarging the pending component.
    source = exercise.mutate(
        "pending_wide.spock", controls,
        ("State { x: 0 }", "any x in 0..513 { State { x } }"),
        ("self.x <= 2", "self.x < 513"),
        ("State { x: 3 }", "State { x: 513 }"),
        ("fn both()", """fn nonnegative(self) -> Bool { self.x >= 0 }
    fn bounded() -> Temporal { always(State::nonnegative) }
    fn peers() -> Temporal {
        all i in 0..2 {
            leads_to(fn(s: State) { s.x == 0 && i == 1 }, fn(s: State) { s.x == i + 2 })
        }
    }
    fn both()"""))
    with (exercise.home / source).open("a") as out:
        out.write("""
model wrong_peer {
    ..strong;
    properties = [State::peers];
}
model siblings {
    ..strong;
    properties = [State::bounded, State::both];
}
""")

    def run(model: str, status: str) -> dict:
        return exercise.run(source, model, status, CONSENT, cwd=exercise.home, room=())

    good = run("strong", "verified-full-constrained")
    assert within(good) == [("live live live", True)] and not good["scope"]["omitted"], good
    some = run("siblings", "verified-projected")
    assert within(some) == [("invariant", False), ("live live live", True)], some
    assert set(dict(some["scope"]["omitted"])) == {"properties", "fairness"}, some
    # Only a raw exit can meet the fairness clause. Safety remains available.
    left = run("exit_only", "verified-projected")
    assert "confined" not in left and "properties" in dict(left["scope"]["omitted"]), left
    for model in ["forgotten", "wrong_peer", "last", "weak"]:
        bad = run(model, "refuted")
        assert bad["confined"]["lasso"]["states"], bad
