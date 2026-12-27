"""Check both endpoints of symbolic fixed-width saturation."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def saturation(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/saturation.spock"
    result = exercise.run(source, "levels", "verified-full", room=())
    assert result["engine"] == "induction", result

    # Require rejection even when the engine supplies no counterexample.
    bad = exercise.finite(dict(graph=exercise.graph(source), model="bad_floor",
                               engine={"large": True}, limit=10000, consent=False))
    assert bad["status"] == "unverified", bad
    counter = exercise.run(source, "bad_floor", "refuted", room=())
    assert counter["states"] == 1 and counter["failure"] == {"predicateFalse": {"slot": 1}}, counter
