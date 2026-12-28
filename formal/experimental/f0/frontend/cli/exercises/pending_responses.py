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
    # Enlarge the admitted set without enlarging the pending component.
    source = exercise.mutate(
        "pending_wide.spock", controls,
        ("State { x: 0 }", "any x in 0..513 { State { x } }"),
        ("self.x <= 2", "self.x < 513"),
        ("State { x: 3 }", "State { x: 513 }"),
        ("fn both()", """fn nonnegative(self) -> Bool { self.x >= 0 }
    fn bounded() -> Temporal { always(State::nonnegative) }
    fn one(self) -> Bool { self.x == 1 }
    fn low(self) -> Bool { self.x < 3 }
    fn stable() -> Temporal { always(State::one ==> always(State::low)) }
    fn waiting(self) -> Bool { self.x < 2 }
    fn unstable() -> Temporal { always(State::one ==> always(State::waiting)) }
    fn other(self) -> Bool { self.x != 1 }
    fn immediate_loss() -> Temporal { always(State::one ==> always(State::other)) }
    fn undefined_goal() -> Temporal {
        leads_to(State::one, fn(s: State) { 1 / (s.x - 500) <= 1 && s.x == 2 })
    }
    fn peers() -> Temporal {
        all i in 0..2 {
            leads_to(fn(s: State) { s.x == 0 && i == 1 }, fn(s: State) { s.x == i + 2 })
        }
    }
    fn both()"""))
    with (exercise.home / source).open("a") as out:
        out.write("""
model persists {
    ..strong;
    properties = [State::stable, State::both];
}
model loses {
    ..strong;
    properties = [State::unstable];
}
model at_trigger { ..strong; properties = [State::immediate_loss]; }
model undefined { ..strong; properties = [State::undefined_goal]; }
model wrong_peer {
    ..strong;
    properties = [State::peers];
}
model siblings {
    ..strong;
    properties = [State::bounded, State::both];
}
""")

    # Exercise the proposer even for models where the engine supplies a lasso first.
    job = exercise.home / "pending"
    job.mkdir()
    (job / "graph.json").write_text(json.dumps(exercise.graph(controls)))
    (job / "wide.json").write_text(json.dumps(exercise.graph(source, exercise.home)))
    (job / "Pending.lean").write_text("""
import Select
import V11ConfinedFast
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
  let wide ← graphFile "wide.json"
  -- The engine reports a lasso before proof replay on the negative cases.
  -- Try the real proof of reaching 2 against each request anyway. They share
  -- the same admitted table, but the goal or fairness can differ.
  let .ok strong := readQ wide "strong" | throw (.userError "strong")
  let .closed states := exploreR strong.refined Select.replayable | throw (.userError "closure")
  let [both] := strong.judged | throw (.userError "expected one property")
  let .ok ds := responsesQ strong states both Select.searchable Select.arcs | throw (.userError "replies")
  let some ways := routesQ Select.searchable Select.arcs strong states | throw (.userError "continuations")
  let accepts := fun (c : ConfinedContext) (j : JudgedQ) (proof : KeptQ) =>
    SuffixQ.rest c j.at_ proof && states.all (SuffixQ.row c j.at_ proof)
  let kept : KeptQ := ⟨ways, ds⟩
  unless accepts strong both kept do throw (.userError "valid replies rejected")
  -- The third live duty falls on the far side of an odd cut.
  let partialProof := { kept with dead := ds.dropLast }
  unless SuffixQ.portion true strong both.at_ partialProof &&
      !SuffixQ.portion false strong both.at_ partialProof do throw (.userError "missing last graph")
  if accepts strong both partialProof then throw (.userError "missing final reply")
  for model in ["weak", "forgotten", "last", "wrong_peer", "exit_only"] do
    let .ok c := readQ wide model | throw (.userError model)
    let [j] := c.judged | throw (.userError model)
    -- Match the number of duties so a length mismatch alone cannot reject the proof.
    if accepts c j ⟨ways, ds.take j.duties.length⟩ then throw (.userError s!"accepted strong evidence for {model}")
  let .ok siblings := readQ wide "siblings" | throw (.userError "siblings")
  let [bounded, replies] := siblings.judged | throw (.userError "expected two siblings")
  unless accepts siblings replies kept && !accepts siblings bounded kept do throw (.userError "wrong occurrence")
  for model in ["persists", "loses", "at_trigger"] do
    let .ok c := readQ wide model | throw (.userError model)
    let .closed vs := exploreR c.refined Select.replayable | throw (.userError model)
    let j :: _ := c.judged | throw (.userError model)
    let accepted := fun nodes => (responsesQ c vs j nodes Select.arcs).isOk
    -- The trigger disappears on the first step. The next step reaches 2.
    if model == "persists" then
      unless accepted 3 && !accepted 2 do throw (.userError model)
    else if accepted Select.searchable then throw (.userError model)
""")
    check.compile_module(exercise.lean, exercise.lib, job, "Pending")

    def run(model: str, status: str) -> dict:
        return exercise.run(source, model, status, CONSENT, cwd=exercise.home, room=())

    good = run("strong", "verified-full-constrained")
    assert exercise.stated[source, "strong"] == "ConfinedStatementV11.Claim"
    assert good["scope"]["constraints"] == [["constraints", 2], ["step_constraints", 3]], good
    assert within(good) == [("live live live", True)] and not good["scope"]["omitted"], good
    # At 500 no response is pending. Its undefined goal still precludes a
    # proof even if the engine supplies the successful answer for this table.
    request = exercise.sent(source, "strong", cwd=exercise.home)
    exercise.withhold_temporal(dict(request, model="undefined"), 513)
    # The closure slice must also reject a missing continuation at its last state.
    job, inputs = exercise.job("pending-last", source, "strong", exercise.home, engine=request["engine"])
    plan = json.loads((job / "plan.json").read_bytes())
    assert plan["route"] == "slotsC" and plan["responsePieces"], plan
    (job / "plan.json").write_text(json.dumps(dict(plan, depth=2)))
    check.prove(exercise.lean, exercise.lib, job, inputs)
    assert check.inspect_job(exercise.lean, exercise.lib, job, inputs)["status"] == "verified-full-constrained"
    # State 0 can reach admitted states and also the excluded exit. Neither
    # kind of edge may be disguised as the other in the response proof.
    slots = job / "slots_00.json"
    hints = json.loads(slots.read_bytes())
    row = hints["slots"][0]
    excluded, admitted = row.index(0), next(i for i, n in enumerate(row) if n)
    row[excluded], row[admitted] = row[admitted], row[excluded]
    slots.write_text(json.dumps(hints))
    (job / "Part00.olean").unlink()
    exercise.rejected("admitted and excluded edges swapped", "Part00 failed", check.compile_module,
                      exercise.lean, exercise.lib, job, "Part00")
    assert "(kernel)" in (job / "Part00.log").read_text()
    # An independent slice must still reject a missing final continuation.
    last = json.loads((job / "cert.json").read_bytes())["states"][-1]
    certificate = job / "confined.json"
    proof = json.loads(certificate.read_bytes())
    ways = proof["properties"][plan["within"][0]]["kept"]["ways"]
    [missing] = [row for row in ways if row[0] == last]
    ways.remove(missing)
    certificate.write_text(json.dumps(proof, separators=(",", ":")))
    check.compile_module(exercise.lean, exercise.lib, job, "Confine0Data")
    (job / "Part11.olean").unlink()
    exercise.rejected("missing last continuation", "Part11 failed", check.compile_module,
                      exercise.lean, exercise.lib, job, "Part11")
    assert "(kernel)" in (job / "Part11.log").read_text()
    # A trigger at 1 also obliges 0 and then 2. Only the raw exit leaves low.
    path = str(exercise.home / source)
    assert exercise.report(path, "persists")["outcome"] == {"kind": "ok"}
    for model, name in [("loses", "unstable"), ("at_trigger", "immediate_loss")]:
        ordinary = exercise.report(path, model)
        assert ordinary["outcome"] == {"kind": "property", "name": f"State::{name}"}, ordinary
    kept = run("persists", "verified-full-constrained")
    assert within(kept) == [("live", True), ("live live live", True)], kept
    assert not kept["scope"]["omitted"], kept
    some = run("siblings", "verified-projected")
    assert within(some) == [("invariant", False), ("live live live", True)], some
    assert set(dict(some["scope"]["omitted"])) == {"properties", "fairness"}, some
    # Only a raw exit can meet the fairness clause. Safety remains available.
    left = run("exit_only", "verified-projected")
    assert "confined" not in left and "properties" in dict(left["scope"]["omitted"]), left
    for model in ["loses", "at_trigger", "forgotten", "wrong_peer", "last", "weak"]:
        bad = run(model, "refuted")
        assert bad["confined"]["lasso"]["states"], bad
