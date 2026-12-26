from __future__ import annotations

import json
from typing import TYPE_CHECKING

from exercise import BESIDE, CONSENT, FAIR

if TYPE_CHECKING:
    from exercise import Exercise


def fair_reach(exercise: Exercise) -> None:
    """Check the omitted property separately. A witness must stay fair even after the hit."""
    def reviewed(source: str, model: str, expected: str | None) -> None:
        path = exercise.home / f"reach-{model}.json"
        result = exercise.run(source, model, "verified-projected", CONSENT, room=(), keep_receipt=True,
                              SPOCK_SOURCE_FAIR_REVIEW=str(path))
        omitted = dict(result["scope"]["omitted"])
        assert "properties" in omitted, result
        assert path.exists(), f"missing fair reachability review for {model}"
        review = json.loads(path.read_bytes())
        assert review["request"] == result["receipt"]["request"] and review["model"] == model
        if expected is None:
            assert review["checked"] == {} and review["reason"], review
            return
        assert "branching" not in result, result
        ordinary = exercise.report(source, model)
        assert not ordinary.get("unchecked"), ordinary
        assert ordinary["outcome"]["kind"] == ("ok" if expected == "holds" else "property"), ordinary
        assert review["checked"] == {f"{omitted['properties']}.0": expected}, review

    path = exercise.home / "reach-fair.json"
    exercise.run(FAIR, "fair", "unverified", room=(), SPOCK_SOURCE_FAIR_REVIEW=str(path))
    assert not path.exists(), "review without projection consent"
    reviewed(FAIR, "fair", "holds")
    original = path.read_bytes()
    exercise.run(FAIR, "unfair_parking", "verified-projected", CONSENT, room=(), SPOCK_SOURCE_FAIR_REVIEW=str(path))
    assert path.read_bytes() == original, "overwrote a previous review"
    reviewed(FAIR, "unfair_parking", "refuted")
    # Remove the independent long queue in the test fixture so the normal finite
    # command can project its safety proof. Only the fairness changes between these two.
    small = exercise.mutate("small-reach.spock", "formal/experimental/f0/frontend/v11_branch/symbolic/controls.spock",
                            ("self.go(2), self.go(4)", "self.go(2)"))
    for model, expected in [("unfair", "refuted"), ("released", "holds"), ("zero", None)]:
        reviewed(str(exercise.home / small), model, expected)
    reviewed(BESIDE, "one_open", None)
