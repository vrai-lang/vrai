"""Safety of two-state predicates written in properties."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def step_safety(exercise: Exercise) -> None:
    from exercise import CONSENT, broken

    pair = "ci/language_pairs/last/two_state.spock"
    for model, kind in [("unit_steps_ok", "ok"), ("unit_steps_bad", "step_property")]:
        report = exercise.report(pair, model)
        assert report["outcome"]["kind"] == kind and not report["unchecked"], report
        status = "verified-full" if kind == "ok" else "refuted"
        result = exercise.run(pair, model, status, CONSENT, room=(), keep_receipt=True)
        assert result["receipt"]["statement"] == "BehaviorStatementV11.Claim", result
        assert not result.get("scope", {}).get("omitted"), result
        if kind == "step_property":
            assert result["failure"] == broken(2), result
            states = result["behavior"]["lasso"]["states"]
            assert states[:2] == [dict(n=0), dict(n=2)], result
