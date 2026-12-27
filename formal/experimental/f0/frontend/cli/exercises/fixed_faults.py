"""Require a checked fixed-width fault, even when wrapping would give a value."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def fixed_faults(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/fixed_faults.spock"
    for model in ("add", "sub", "mul", "negate", "divide", "residue", "narrow",
                  "negative", "to_signed", "shift", "backwards"):
        report = exercise.report(source, model)
        outcome = report["outcome"]
        assert (outcome["kind"], outcome.get("cause")) == ("error", "undefined"), (model, report)
        assert [step["state"] for step in report["trace"]] == [{"n": 0}, {"n": 1}], (model, report)
        result = exercise.run(source, model, "refuted", room=())
        assert result["states"] == 2 and result["failure"] == {"predicateFault": {"slot": 0}}, result
