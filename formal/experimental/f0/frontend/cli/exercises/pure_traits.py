"""Trait methods must resolve to one conforming implementation."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def pure_traits(exercise: Exercise) -> None:
    source = "ci/language_coverage/pure_trait.spock"
    exercise.run(source, "capped_ok", "verified-full", room=())
    bad = exercise.run(source, "capped_bad", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # Only the trait changes. Merely treating the implementation as inherent
    # would overlook both the mismatched result and the missing method.
    for signature in ("fn cap(self) -> Bool;", "fn limit(self) -> Int;"):
        path = exercise.mutate("invalid.spock", source, ("fn cap(self) -> Int;", signature))
        request = dict(graph=exercise.graph(path, exercise.home), model="capped_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "pure trait" in result["reason"], result
