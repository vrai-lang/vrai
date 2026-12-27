"""Match integer patterns exactly, including negative and non-integral subjects."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def rational_patterns(exercise: Exercise) -> None:
    source = "ci/language_coverage/rational_patterns.spock"
    for name, outcome in (("selected_ok", "ok"), ("selected_bad", "invariant")):
        report = exercise.report(source, name)
        assert report["outcome"]["kind"] == outcome, report

    exercise.run(source, "selected_ok", "verified-full", room=())
    exercise.run(source, "selected_bad", "refuted", room=())

    # The same syntax still cannot match an unrelated type.
    path = exercise.mutate("wrong.spock", source, ("Rational::new(3 * self.n - 2, 2)", "true"))
    request = dict(graph=exercise.graph(path, exercise.home), model="selected_ok", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "pattern type" in result["reason"], result
