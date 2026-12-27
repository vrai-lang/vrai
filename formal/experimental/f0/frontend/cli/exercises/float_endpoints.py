"""Keep float-to-Int conversion errors distinct from checked counterexamples."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def float_endpoints(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/float_endpoints.spock"
    fits = exercise.report(source, "fits")
    assert fits["outcome"] == {"kind": "ok"} and fits["distinct"] == 2, fits
    exercise.run(source, "fits", "verified-full", room=())

    for model in ("lower", "upper", "nonfinite", "invalid"):
        report = exercise.report(source, model)
        outcome = report["outcome"]
        assert (outcome["kind"], outcome.get("cause")) == ("error", "internal"), report
        reason = "does not fit in Int" if model in ("lower", "upper") else "cannot convert non-finite"
        assert reason in outcome["message"], report
        assert [step["state"] for step in report["trace"]] == [{"n": 0}, {"n": 1}], report
        refused = exercise.run(source, model, "unverified", room=())
        assert refused["reason"] == "engine refused: " + outcome["message"], refused
