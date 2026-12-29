from __future__ import annotations

import json
from typing import TYPE_CHECKING

import check
from exercise import CONSENT

if TYPE_CHECKING:
    from exercise import Exercise


def hidden(exercise: Exercise) -> None:
    """An action hidden from a log can still violate a state invariant."""
    source = "formal/experimental/f0/frontend/cli/hidden.spock"
    roles = dict(position=2, names=["change", "clear"])
    if exercise.run(source, "nested", "verified-full")["hidden"] != roles:
        raise AssertionError("hidden action or outcome drift")
    failed = exercise.run(source, "dirty", "refuted")
    if not (failed["hidden"] == roles and failed["scope"]["omitted"] == []):
        raise AssertionError(failed)
    if not (failed["states"] == 2 and failed["failure"] == {"predicateFalse": {"slot": 0}}):
        raise AssertionError(failed)
    # A single path must reach the same action through the nested call.
    for model, status, outcome in [
        ("single", "verified-full", dict(kind="ok")),
        ("single_dirty", "refuted", dict(kind="invariant", name="State::clean")),
    ]:
        if exercise.report(source, model)["outcome"] != outcome:
            raise AssertionError("hidden action or outcome drift")
        found = exercise.run(source, model, status, room=())
        if not (found["hidden"] == dict(position=2, names=["change"])):
            raise AssertionError(found)
        if status == "refuted":
            if not (found["states"] == 2 and found["failure"] == {"predicateFalse": {"slot": 0}}):
                raise AssertionError(found)
    # Expanding the invariant list changes the graph. Its hidden steps still count,
    # but only the inductive declaration has a wrapper on this route.
    combined = exercise.run(source, "combined", "refuted", CONSENT)
    if not (combined["scope"]["omitted"] == [["hidden", 2]] and "hidden" not in combined):
        raise AssertionError(combined)
    if not (combined["inductive"] == dict(position=4, names=["clean"])):
        raise AssertionError(combined)
    if not (combined["states"] == 2 and combined["failure"] == {"predicateFalse": {"slot": 0}}):
        raise AssertionError(combined)
    for model in ("bad_init", "bad_next", "not_called", "duplicate", "predicate"):
        refused = exercise.run(source, model, "unverified", CONSENT)
        if not (refused["reason"].startswith("engine refused: ")):
            raise AssertionError(refused)
        # Even bypassing the engine, Lean must not account for a malformed list.
        behind = exercise.finite(dict(graph=exercise.graph(source), model=model, consent=False, limit=10000))
        if not (behind["status"] == "unverified"):
            raise AssertionError(behind)

    job, inputs = exercise.job("hidden-actions", source, "nested")
    check.prove(exercise.lean, exercise.lib, job, inputs)
    if check.inspect_job(exercise.lean, exercise.lib, job, inputs)["hidden"] != roles:
        raise AssertionError("hidden action or outcome drift")
    packet = json.loads((job / "packet.json").read_text())
    for label, changed in [("absent", None), ("wrong slot", dict(roles, position=1)),
                           ("missing name", dict(roles, names=["change"])),
                           ("reordered", dict(roles, names=["clear", "change"]))]:
        (job / "packet.json").write_text(json.dumps(dict(packet, trace=dict(packet["trace"], hidden=changed))))
        exercise.rejected(label, "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
        if "evidence drift" not in (job / "Audit.log").read_text():
            raise AssertionError((job / "Audit.log").read_text())

    sensor = "spock/examples/sensor_trace.spock"
    listed = dict(position=3, names=["sample"])
    if exercise.run(sensor, "hidden_samples", "verified-full")["hidden"] != listed:
        raise AssertionError("hidden action or outcome drift")
    stale = exercise.run(sensor, "stale_at_start", "refuted", CONSENT)
    if not (stale["hidden"] == listed and stale["scope"]["omitted"] == [["expect", 6]]):
        raise AssertionError(stale)
    if not (stale["states"] == 1 and "propertyFalse" in stale["failure"]):
        raise AssertionError(stale)
