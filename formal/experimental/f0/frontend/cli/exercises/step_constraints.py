from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

import check
from smoke import check as source_check, need_json

if TYPE_CHECKING:
    from exercise import Exercise


def step_constraints(exercise: Exercise) -> None:
    """Step constraints apply only to transitions. Excluded targets still owe safety."""
    source = "formal/experimental/f0/frontend/cli/step_constraints.spock"
    proof = exercise.run(source, "count", "verified-full-constrained", keep_receipt=True)
    print(json.dumps(proof), flush=True)
    assert proof["engine"] == "induction", proof
    scope = dict(omitted=[], constraints=[["step_constraints", 3]], pending=[])
    need_json(proof["scope"], scope)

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
        print(model, json.dumps(result), flush=True)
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
            print(model, "refused:", error, flush=True)
        else:
            raise AssertionError(f"{model} got a symbolic certificate")

    earlier_filters(exercise, source, scope)


def earlier_filters(exercise: Exercise, source: str, scope: dict) -> None:
    from exercise import CONSENT, ROOM

    # State::short first fails at 12001. The first excluded successor still owes
    # safety, but now it is 12000 or 11999 and the search must stop there.
    model = "hidden_failure"
    copy = exercise.home / "earlier-filter.spock"
    path = str(copy)

    def set_bound(bound: int) -> None:
        exercise.mutate(copy.name, source, ("next.n <= 12000", f"next.n <= {bound}"))

    # Keep the path, model and consent identical to the receipt challenges below.
    # Collect both answers before requiring proofs so a refusal retains both diagnostics.
    requests: dict[int, str] = {}
    answers: dict[int, dict] = {}
    for bound in (11999, 11998):
        set_bound(bound)
        ordinary = exercise.report(path, model)
        requests[bound] = sha256(exercise.request(path, model)).hexdigest()
        print(json.dumps(dict(bound=bound, source=check.digest(copy), request=requests[bound],
                              outcome=ordinary["outcome"], distinct=ordinary["distinct"],
                              unchecked=ordinary["unchecked"])), flush=True)
        assert ordinary["outcome"] == dict(kind="ok") and not ordinary["unchecked"], ordinary
        need_json(ordinary["distinct"], bound + 1)
        answers[bound] = source_check(str(exercise.binary), path, model, *ROOM, CONSENT)

    for bound, result in answers.items():
        assert result["status"] == "verified-full-constrained", (bound, result)
        assert (result["engine"], result["semantics"]) == ("induction", "v1.1"), result
        need_json(result["scope"], scope)
        receipt = result["receipt"]
        assert receipt["statement"] == "SourceStatementV11.Claim" and receipt["request"] == requests[bound], receipt
        assert receipt["invariants"] in ("declared", "proposed"), receipt

    assert requests[11999] != requests[11998]
    exercise.tampered("missing step constraint", "result['scope']['constraints'].clear()",
                      "constraint drift", path, model)
    for old, new in [(11999, 11998), (11998, 11999)]:
        set_bound(new)
        exercise.tampered(f"filter {old} for {new}", f"result['receipt']['request'] = {requests[old]!r}",
                          "stale receipt", path, model)
