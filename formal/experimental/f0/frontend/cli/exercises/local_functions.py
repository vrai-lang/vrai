"""A function signature on a local binding supplies types and constrains the value."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def local_functions(exercise: Exercise) -> None:
    source = "ci/language_coverage/local_function.spock"
    exercise.run(source, "within_ok", "verified-full", room=())
    bad = exercise.run(source, "within_bad", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    named = (
        ("struct State", "fn increment(x: Int) -> Int { x + 1 }\nstruct State"),
        ("fn(x) { x + offset }", "increment"),
        ("plus(1)", "plus(offset)"),
    )
    path = exercise.mutate("named.spock", source, *named)
    exercise.run(path, "within_ok", "verified-full", cwd=exercise.home, room=())

    # The call would work if the annotation were silently discarded.
    for ty in ("fn(Bool) -> Int", "fn(Int) -> Bool"):
        path = exercise.mutate("wrong.spock", source, *named, ("fn(Int) -> Int", ty))
        request = dict(graph=exercise.graph(path, exercise.home), model="within_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "another type" in result["reason"], result
