"""A constructor uses its expected type even with multiple applications."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def generic_variants(exercise: Exercise) -> None:
    source = "ci/language_coverage/generic_variant.spock"
    predicate = "match c { Filled(x) => x <= 1, Vacant => false }"
    path = exercise.mutate("two.spock", source, (predicate,
        f"let ok: Cell<Bool> = Filled({predicate}); match ok {{ Filled(b) => b, Vacant => false }}"))
    exercise.run(path, "filled_ok", "verified-full", cwd=exercise.home, room=())
    bad = exercise.run(path, "filled_bad", "refuted", cwd=exercise.home, room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    wrong = exercise.mutate("wrong.spock", source, ("Cell<Int>", "Cell<Bool>"), ("x <= 1", "x"))
    request = dict(graph=exercise.graph(wrong, exercise.home), model="filled_ok", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "type mismatch" in result["reason"], result
