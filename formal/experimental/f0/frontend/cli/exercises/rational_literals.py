"""Exact decimal scaling and refusals independent of the engine's lowering."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def rational_literals(exercise: Exercise) -> None:
    source = "ci/language_coverage/decimal.spock"
    # All these rates equal 1/8. Trimming the last one's fractional zeros
    # before building the denominator keeps the power of ten within i128.
    for i, literal in enumerate(("125e-3", "0.0125E+1", "0.125" + "0" * 40)):
        path = exercise.mutate(f"rate{i}.spock", source, ("1.25e-1", literal))
        exercise.run(path, "scaled_ok", "verified-full", cwd=exercise.home, room=())
        exercise.run(path, "scaled_bad", "refuted", cwd=exercise.home, room=())

    zero = exercise.mutate("zero.spock", source, ("1.25e-1", "-0e2147483647"))
    exercise.run(zero, "scaled_bad", "verified-full", cwd=exercise.home, room=())

    # Ask the reader directly. An invalid scale, a denominator outside i64
    # or an explicit float suffix must not yield a rational certificate.
    for i, literal in enumerate(("0e2147483648", "1e-2147483648", "1e-19", "0.125f64")):
        path = exercise.mutate(f"invalid{i}.spock", source, ("1.25e-1", literal))
        request = dict(graph=exercise.graph(path, exercise.home), model="scaled_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "literal" in result["reason"], result
