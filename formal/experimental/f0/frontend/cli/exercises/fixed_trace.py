"""Replay a short counterexample through a large tree with fixed-width state."""
from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def fixed_trace(exercise: Exercise) -> None:
    from exercise import CONSENT, STEP_SLOT

    source = "formal/experimental/f0/frontend/cli/fixed_trace.spock"
    predicate = {"predicateFalse": {"slot": 0}}
    cases = [("overflow", "error", "stepFault", 16),
             ("too_deep", "invariant", predicate, 15),
             ("wide_start", "invariant", predicate, 1)]
    for model, kind, failure, length in cases:
        report = exercise.report(source, model)
        assert report["outcome"]["kind"] == kind and report["distinct"] > 10000, report
        if kind == "error":
            assert report["outcome"]["cause"] == "undefined", report
        result = exercise.run(source, model, "refuted", room=())
        assert result["states"] == len(report["trace"]) == length, result
        assert result["failure"] == failure and result["engine"] == "finite", result

    # Move the witness to a different slice, leaving every range and the
    # violation itself intact. The kernel has to reject the claimed start.
    request = exercise.sent(source, "wide_start")
    job = exercise.home / "jobs" / "wrong-start-slice"
    job.mkdir(parents=True)
    inputs = check.stage(job, request)
    check.propose(exercise.lean, exercise.lib, job, inputs)
    plan = json.loads((job / "plan.json").read_bytes())
    slices = plan["starts"]
    assert not slices[0][1] and slices[-1][1], slices
    slices[0][1], slices[-1][1] = True, False
    (job / "plan.json").write_text(json.dumps(plan))
    exercise.rejected("wrong start slice", "Part0 failed", check.prove, exercise.lean, exercise.lib, job, inputs)

    # An existing step violation also needs the wire when the search stops at one state.
    step = exercise.run("spock/examples/sequence_window.spock", "clamped_sequence", "refuted",
                        CONSENT, "--experimental-source-limit", "1", room=())
    assert step["failure"] == STEP_SLOT and step["states"] == 3, step

    # Search cannot rediscover the violation here. Even with a real fault at
    # the end, a different start or a missing edge is no counterexample.
    request = exercise.sent(source, "overflow", "--experimental-source-limit", "1")
    trace = request["engine"]["trace"]
    state = trace[0]["state"]
    assert state["stream"] == {"type": "u64", "value": "18446744073709551615"}
    assert exercise.finite(request)["status"] == "refuted"
    original = state["offset"]
    for bad in ({"type": "u8", "value": "-128"}, {"type": "i16", "value": "-128"},
                {"type": "i8", "value": "-129"}, {"type": "i8", "value": "-0128"},
                {"type": "i8", "value": "-128", "extra": True},
                {"type": "i8", "value": "-127"}, -128):
        state["offset"] = bad
        refused = exercise.finite(request)
        assert refused["status"] == "unverified" and "receipt" not in refused, (bad, refused)
    state["offset"] = original
    del trace[1]
    refused = exercise.finite(request)
    assert refused["status"] == "unverified" and "receipt" not in refused, refused
