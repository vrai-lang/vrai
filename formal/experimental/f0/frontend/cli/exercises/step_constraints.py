from __future__ import annotations

from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def step_constraints(exercise: Exercise) -> None:
    """Step constraints apply only to transitions. Excluded targets still owe safety."""
    source = "formal/experimental/f0/frontend/cli/step_constraints.spock"
    proof = exercise.run(source, "count", "verified-full-constrained")
    assert proof["engine"] == "induction", proof
    assert proof["scope"] == dict(omitted=[], constraints=[["step_constraints", 3]], pending=[]), proof

    # Ask the declared-invariant route too, independently of the engine's finite search.
    # Both orders of the settings must exclude the target before the step predicate faults.
    cases = "formal/experimental/f0/frontend/v11/controls/stepped.spock"
    for model, positions in [
            ("rising", [["step_constraints", 3]]),
            ("falling", [["step_constraints", 3]]),
            # The scope carries a slot for each predicate, including repetitions.
            ("both", [["constraints", 2]] * 3 + [["step_constraints", 4]] * 3),
            ("both_turned", [["step_constraints", 0]] * 2 + [["constraints", 4]])]:
        job, inputs = exercise.job("step-filter-" + model, cases, model, engine={"large": True})
        check.prove(exercise.lean, exercise.lib, job, inputs)
        result = check.inspect_job(exercise.lean, exercise.lib, job, inputs)
        assert (result["status"], result["engine"]) == ("verified-full-constrained", "induction"), result
        assert result["scope"] == dict(omitted=[], constraints=positions, pending=[]), result

    # An unsafe excluded state, a faulting constraint and a deadlock are not certificates.
    for path, model, reason in [
            (source, "hidden_failure", "outside the constraints"),
            (source, "undefined_filter", "step constraint"),
            (cases, "hides", "outside the constraints"),
            (cases, "faulting", "a step constraint faults"),
            (cases, "stuck", "a deadlock")]:
        try:
            exercise.job("step-refused-" + model, path, model, engine={"large": True})
        except check.Refusal as error:
            assert str(error).startswith("no symbolic certificate: ") and reason in str(error), (model, error)
        else:
            raise AssertionError(f"{model} got a symbolic certificate")
