"""A property failure with a fairness view needs more than a loop."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def view_lasso(exercise: Exercise) -> None:
    from exercise import broken

    source = "formal/experimental/f0/frontend/v11/controls/behavior/views.spock"
    views = [dict(position=2, index=0)]
    for model, name in [("constant", "eventually_two"), ("hidden", "eventually_set")]:
        assert exercise.report(source, model)["outcome"] == dict(kind="property", name=f"State::{name}")
        found = exercise.run(source, model, "refuted", room=())
        assert found["failure"] == broken(3) and found["scope"]["omitted"] == [], found
        assert found["behavior"]["views"] == views and found["behavior"]["lasso"]["states"], found

    assert exercise.report(source, "viewed")["outcome"] == dict(kind="ok")
    assert exercise.run(source, "viewed", "verified-full", room=())["behavior"]["views"] == views

    request = exercise.sent(source, "constant")
    engine = request["engine"]
    assert engine["temporal"]["answers"] == ["fails"]

    def route(label: str, model: str, supplied: dict) -> str:
        job = exercise.home / "jobs" / f"view-lasso-{label}"
        job.mkdir(parents=True)
        check.stage(job, dict(request, model=model, engine=supplied))
        check.compile_module(exercise.lean, exercise.lib, job, "Propose")
        return json.loads((job / "plan.json").read_bytes())["route"]

    # Without a supplied loop the search must find its own. Neither a state
    # set missing successors nor a view fault at 1 (off the loop) suffices.
    assert route("search", "constant", dict(engine, temporal=dict(answers=["fails"]))) == "lasso"
    cert = engine["certificate"]
    partial = dict(engine, certificate=dict(cert, nodes=cert["nodes"][:1]))
    assert route("partial", "constant", partial) != "lasso"
    assert route("fault", "view_faults_aside", engine) != "lasso"
