"""A trace role never removes a step or turns a projected check into a full one."""
from __future__ import annotations

from typing import TYPE_CHECKING

from exercise import CONSENT, CONSENT_REQUIRED

if TYPE_CHECKING:
    from exercise import Exercise


def trace_roles(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/trace_roles.spock"
    for model, omitted in (
        ("sender", [["inputs", 2]]),
        ("no_driver", [["inputs", 2], ["environment", 3]]),
        ("network", [["inputs", 2], ["environment", 5]]),
    ):
        denied = exercise.run(source, model, "unverified")
        assert denied["reason"].startswith(CONSENT_REQUIRED), denied
        result = exercise.run(source, model, "verified-projected", CONSENT)
        if model == "network":
            assert result["hidden"] == dict(position=4, names=["deliver"]), result
        assert result["scope"] == dict(omitted=omitted, constraints=[], pending=[]), result

    # Only the hidden environment step can break this invariant.
    failed = exercise.run(source, "broken", "refuted", CONSENT)
    assert failed["states"] == 3 and failed["failure"] == {"predicateFalse": {"slot": 0}}, failed
    assert failed["scope"]["omitted"] == [["inputs", 2], ["environment", 5]], failed
