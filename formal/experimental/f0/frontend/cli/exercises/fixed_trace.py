"""Replay a short counterexample through a large tree with fixed-width state."""
from __future__ import annotations

from copy import deepcopy
import json
from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def interior(exercise: Exercise, request: dict) -> None:
    """Keep both ends of the overflow witness and break only its interior."""
    from exercise import UNTRIED

    trace = request["engine"]["trace"]
    assert request["limit"] == 1 and len(trace) == 16
    mid = len(trace) // 2
    parent, current, child = (step["state"] for step in trace[mid - 1:mid + 2])
    assert all(type(s["node"]) is int for s in (parent, current, child))
    assert 1 <= parent["node"] < current["node"] < 32768
    side = current["node"] - 2 * parent["node"]
    assert side in (0, 1) and child["node"] - 2 * current["node"] in (0, 1)
    sibling = 2 * parent["node"] + (1 - side)
    assert sibling < 32768 and sibling != current["node"]
    assert all(child["node"] != 2 * sibling + bit for bit in (0, 1))

    # descend preserves both fixed-width fields. One smaller than the maximum
    # still needs the full unsigned width, and the next state restores the maximum.
    maximum = (1 << 64) - 1
    assert current["stream"] == {"type": "u64", "value": str(maximum)}
    assert current == dict(parent, node=current["node"])
    assert child == dict(current, node=child["node"])
    for field, value in (("node", sibling), ("stream", dict(current["stream"], value=str(maximum - 1)))):
        changed = deepcopy(request)
        steps = changed["engine"]["trace"]
        steps[mid]["state"][field] = value
        assert steps[:mid] == trace[:mid] and steps[mid + 1:] == trace[mid + 1:]

        # A failed decode would also fall back to the capped search. Check that
        # Lean proposed the edited path, last state first, with the same fault.
        job = exercise.home / "jobs" / f"interior-{field}"
        job.mkdir(parents=True)
        inputs = check.stage(job, changed)
        check.propose(exercise.lean, exercise.lib, job, inputs)
        cert = json.loads((job / "cert.json").read_bytes())
        assert cert["failure"] == ["step"] and len(cert["states"]) == len(trace), cert
        for entry, decoded in zip(steps, reversed(cert["states"])):
            state = entry["state"]
            expected = [state["node"], int(state["offset"]["value"]), int(state["stream"]["value"])]
            assert decoded["a"] == expected, (decoded, expected)

        refused = exercise.finite(changed)
        print(json.dumps(dict(field=field, index=mid, before=current, after=steps[mid]["state"],
                              request=check.digest_of(changed), result=refused)), flush=True)
        assert refused["status"] == "unverified" and "receipt" not in refused, (field, refused)
        assert refused["reason"] == UNTRIED, (field, refused)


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
    intact = exercise.finite(request)
    print(json.dumps(dict(trace=trace, request=check.digest_of(request), result=intact)), flush=True)
    assert intact["status"] == "refuted" and intact["failure"] == "stepFault" and intact["states"] == 16, intact
    assert intact["receipt"]["request"] == check.digest_of(request), intact
    interior(exercise, request)

    assert trace[0]["state"]["stream"] == {"type": "u64", "value": "18446744073709551615"}
    for bad in ({"type": "u8", "value": "-128"}, {"type": "i16", "value": "-128"},
                {"type": "i8", "value": "-129"}, {"type": "i8", "value": "-0128"},
                {"type": "i8", "value": "-128", "extra": True},
                {"type": "i8", "value": "-127"}, -128):
        changed = deepcopy(request)
        changed["engine"]["trace"][0]["state"]["offset"] = bad
        refused = exercise.finite(changed)
        assert refused["status"] == "unverified" and "receipt" not in refused, (bad, refused)
    shortened = deepcopy(request)
    del shortened["engine"]["trace"][1]
    refused = exercise.finite(shortened)
    assert refused["status"] == "unverified" and "receipt" not in refused, refused
