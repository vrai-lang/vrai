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
    assert exercise.run(source, "nested", "verified-full")["hidden"] == roles
    failed = exercise.run(source, "dirty", "refuted")
    assert failed["hidden"] == roles and failed["scope"]["omitted"] == [], failed
    assert failed["states"] == 2 and failed["failure"] == {"predicateFalse": {"slot": 0}}, failed
    # A single path must reach the same action through the nested call.
    for model, status, outcome in [
        ("single", "verified-full", dict(kind="ok")),
        ("single_dirty", "refuted", dict(kind="invariant", name="State::clean")),
    ]:
        assert exercise.report(source, model)["outcome"] == outcome
        found = exercise.run(source, model, status, room=())
        assert found["hidden"] == dict(position=2, names=["change"]), found
        if status == "refuted":
            assert found["states"] == 2 and found["failure"] == {"predicateFalse": {"slot": 0}}, found
    # Expanding the invariant list changes the graph. Its hidden steps still count,
    # but only the inductive declaration has a wrapper on this route.
    combined = exercise.run(source, "combined", "refuted", CONSENT)
    assert combined["scope"]["omitted"] == [["hidden", 2]] and "hidden" not in combined, combined
    assert combined["inductive"] == dict(position=4, names=["clean"]), combined
    assert combined["states"] == 2 and combined["failure"] == {"predicateFalse": {"slot": 0}}, combined
    for model in ("bad_init", "bad_next", "not_called", "duplicate", "predicate"):
        refused = exercise.run(source, model, "unverified", CONSENT)
        assert refused["reason"].startswith("engine refused: "), refused
        # Even bypassing the engine, Lean must not account for a malformed list.
        behind = exercise.finite(dict(graph=exercise.graph(source), model=model, consent=False, limit=10000))
        assert behind["status"] == "unverified", behind

    job, inputs = exercise.job("hidden-actions", source, "nested")
    check.prove(exercise.lean, exercise.lib, job, inputs)
    assert check.inspect_job(exercise.lean, exercise.lib, job, inputs)["hidden"] == roles
    packet = json.loads((job / "packet.json").read_text())
    for label, changed in [("absent", None), ("wrong slot", dict(roles, position=1)),
                           ("missing name", dict(roles, names=["change"])),
                           ("reordered", dict(roles, names=["clear", "change"]))]:
        (job / "packet.json").write_text(json.dumps(dict(packet, hidden=changed)))
        exercise.rejected(label, "Audit failed", check.compile_module, exercise.lean, exercise.lib, job, "Audit")
        assert "evidence drift" in (job / "Audit.log").read_text()

    sensor = "spock/examples/sensor_trace.spock"
    listed = dict(position=3, names=["sample"])
    assert exercise.run(sensor, "hidden_samples", "verified-full")["hidden"] == listed
    stale = exercise.run(sensor, "stale_at_start", "refuted", CONSENT)
    assert stale["hidden"] == listed and stale["scope"]["omitted"] == [["expect", 6]], stale
    assert stale["states"] == 1 and "propertyFalse" in stale["failure"], stale
