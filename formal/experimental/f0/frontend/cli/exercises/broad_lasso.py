"""Fair counterexamples do not need a closed set of states."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def broad_lasso(exercise: Exercise) -> None:
    """Replay a fair violation both above the product bound and without a closure."""
    from exercise import broken

    def route(name: str, request: dict) -> str:
        job = exercise.home / "jobs" / name
        job.mkdir(parents=True)
        check.stage(job, request)
        check.compile_module(exercise.lean, exercise.lib, job, "Propose")
        return json.loads((job / "plan.json").read_bytes())["route"]

    cases = [("acp_nb", "decision_reached_no_fault"), ("acp_sb", "decision_reached_no_fault"), ("acp_sb", "ac5")]
    missed = []
    without_closure = None
    for spec, model in cases:
        source = f"spock/specs/{spec}.spock"
        request = exercise.sent(source, model)
        engine = request["engine"]
        words = engine.get("temporal", {})
        assert words["answers"] == ["fails"] and "lasso" in words, words
        if engine.get("large"):
            without_closure = request
        if route(f"{spec}-{model}", request) != "lasso":
            missed.append((spec, model))
    assert not missed, missed

    for spec, model in cases:
        found = exercise.run(f"spock/specs/{spec}.spock", model, "refuted", room=())
        assert found["failure"] == broken(4), found
        assert found["scope"] == dict(constraints=[], omitted=[], pending=[]), found
        assert found["behavior"]["fairness"] and found["behavior"]["lasso"]["states"], found

    # No closure is available here. A rejected lasso must leave induction available.
    assert without_closure is not None
    engine = without_closure["engine"]
    words = engine["temporal"]
    loop = words["lasso"]
    for name, change in [
            ("wrong-index", dict(lasso=dict(loop, index=1))),
            ("wrong-word", dict(answers=["holds"])),
            ("bad-back", dict(lasso=dict(loop, back=len(loop["states"])))),
            ("park-at-start", dict(lasso=dict(loop, states=loop["states"][:1], back=None)))]:
        other = dict(engine, temporal=dict(words, **change))
        assert route(name, dict(without_closure, engine=other)) == "symbolic", name
