"""A fairness view has to be defined beyond the loop that witnesses failure."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT, broken

if TYPE_CHECKING:
    from exercise import Exercise


def fairness_views(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/fairness_views.spock"
    for model, failure in [
        ("bypass", broken(2)),
        ("visit", None),
        ("misses", {"fairnessFalse": dict(position=3, index=0, clause=0)}),
        ("matches", None),
    ]:
        stock = exercise.report(source, model)
        result = exercise.run(source, model, "refuted" if failure else "verified-full", CONSENT,
                              room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
        assert result.get("failure") == failure, result
        if failure:
            name = "State::visit" if model == "bypass" else "refines progress via State::image: fairness"
            assert stock["outcome"] == dict(kind="property", name=name), stock
            assert result["scope"]["omitted"] == [], result
            assert result["behavior"]["lasso"] == dict(states=[dict(n=0), dict(n=1)], back=0), result
        else:
            assert stock["outcome"] == dict(kind="ok"), stock

    # A valid loop on 0 and 1 cannot answer for the reachable state 2.
    engine = exercise.exported(source, "bypass")
    assert engine is not None
    for model, name, change in [
        ("bypass", "missing-view-state", "state"),
        ("bypass", "wrong-view-back", "back"),
        ("misses", "missing-image-state", "state"),
    ]:
        request = engine if model == "bypass" else exercise.exported(source, model)
        job, inputs = exercise.job(name, source, model, engine=request)
        path = job / ("lasso.json" if model == "bypass" else "clause.json")
        evidence = json.loads(path.read_bytes())
        assert len(evidence["states"]) == 3, evidence
        if change == "state":
            evidence["states"] = [v for v in evidence["states"] if v["a"] != [2]]
            assert len(evidence["states"]) == 2
        else:
            evidence["properties"]["2.0"]["lasso"]["back"] = 1
        path.write_text(json.dumps(evidence))
        exercise.rejected(name, "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)

    # Remove the supplied loop. Search must still find and replay one.
    found = dict(engine, temporal=dict(answers=["fails"]))
    job, inputs = exercise.job("searched-view", source, "bypass", engine=found)
    check.prove(exercise.lean, exercise.lib, job, inputs)
    result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
    assert result["failure"] == broken(2), result
    packet = json.loads((job / "packet.json").read_bytes())
    assert len(packet["behavior"]["fairness"]) == 2
    packet["behavior"]["fairness"].pop()
    (job / "packet.json").write_text(json.dumps(packet, separators=(",", ":")))
    exercise.rejected("missing fairness instance", "Audit failed", check.compile_module,
                      exercise.lean, exercise.lib, job, "Audit")
    assert "evidence drift" in (job / "Audit.log").read_text()

    # A locally fair loop cannot answer for a fault at 2. The selector must
    # decline it even when the engine supplies the loop and all three states.
    job, _ = exercise.job("undefined-view", source, "faulty", engine=engine)
    assert not (job / "lasso.json").exists()
