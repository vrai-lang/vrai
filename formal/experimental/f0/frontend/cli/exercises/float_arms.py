"""Check source patterns with inferred and explicit widths and exact decimals."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def float_arms(exercise: Exercise) -> None:
    source = "ci/language_coverage/float_arms.spock"
    home = exercise.home
    for width in ("f32", "f64"):
        path = exercise.mutate(f"arm_{width}.spock", source,
                               (": f32", f": {width}"), ("1e-1f32", f"1e-1{width}"))
        exercise.run(path, "rounded_ok", "verified-full", cwd=home, room=())
        bad = exercise.run(path, "rounded_bad", "refuted", cwd=home, room=())
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    exact = exercise.mutate("arm_exact.spock", source, (": f32", ": Rational"),
                            ("0.0 => false,", "0.125 => false,"), ("1e-1f32", "0.10"))
    exercise.run(exact, "rounded_ok", "verified-full", cwd=home, room=())
    exercise.run(exact, "rounded_bad", "refuted", cwd=home, room=())

    # A suffix selects the literal width. Reject a mismatch in the reader
    # itself, even without Rust's type check.
    wrong = exercise.mutate("arm_wrong.spock", source, ("1e-1f32", "1e-1f64"))
    result = exercise.finite(dict(graph=exercise.graph(wrong, home), model="rounded_ok",
                                  consent=False, limit=10_000))
    assert result["status"] == "unverified" and "pattern type" in result["reason"], result
