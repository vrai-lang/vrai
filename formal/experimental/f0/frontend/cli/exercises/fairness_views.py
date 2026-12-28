"""A fairness view has to be defined beyond the loop that witnesses failure."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT, ROOT, broken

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
    # A second spec clause leaves the first violation unchanged, but its
    # view also has to be defined at 2, outside the supplied loop.
    spec = exercise.mutate("spec-view.spock", source, (
        "fairness = [strongly_fair(State::next, changes: fn(s: State) { s.n == 2 })];\n}",
        "fairness = [strongly_fair(State::next, changes: fn(s: State) { s.n == 2 }), "
        "weakly_fair(State::alternate, changes: fn(s: State) { 1 / (s.n - 2) })];\n}"))
    for model, file, path, cwd, answer in [
        ("faulty", "lasso.json", source, ROOT, engine),
        ("misses", "clause.json", spec, exercise.home, exercise.exported(source, "misses")),
    ]:
        # First replay the same loop with a total view. Lend its plan and
        # complete evidence to the faulty request, bypassing the selector.
        fixed = exercise.mutate("total-" + model + ".spock", str(cwd / path),
                                ("2 - s.n", "3 - s.n") if model == "faulty" else ("s.n - 2", "s.n - 3"))
        donor, valid = exercise.job("total-" + model, fixed, model, exercise.home, engine=answer)
        assert json.loads((donor / "plan.json").read_bytes())["viewClosure"]
        check.prove(exercise.lean, exercise.lib, donor, valid)
        selected, _ = exercise.job("undefined-" + model, path, model, cwd, engine=answer)
        assert not (selected / file).exists()

        # The selector may have left a safety certificate. Stage only
        # the borrowed loop so a second certificate cannot mask the fault.
        job, inputs = exercise.job("forced-" + model, path, model, cwd, propose=False, engine=answer)
        for item in ("plan.json", "packet.json", file):
            (job / item).write_bytes((donor / item).read_bytes())
        exercise.rejected(model, "Verify failed", check.prove, exercise.lean, exercise.lib, job, inputs)
        log = (job / "Verify.log").read_text()
        view = "behaving.sees" if model == "faulty" else "behaving.goalSees"
        assert "(kernel)" in log and view in log, log
        assert not (job / "Verify.olean").exists()
