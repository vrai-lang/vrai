"""A record literal gets its concrete declaration from its expected type."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def generic_records(exercise: Exercise) -> None:
    source = "ci/language_coverage/generic_struct.spock"
    # Two instantiations in one expression. The second stores the result of
    # reading the first, so reusing either field type for both would fail.
    path = exercise.mutate("two.spock", source,
                           ("b.value <= 1", "let ok: Boxed<Bool> = Boxed { value: b.value <= 1 }; ok.value"))
    exercise.run(path, "boxed_ok", "verified-full", cwd=exercise.home, room=())
    bad = exercise.run(path, "boxed_bad", "refuted", cwd=exercise.home, room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    wrong = exercise.mutate("wrong.spock", source, ("Boxed<Int>", "Boxed<Bool>"), ("b.value <= 1", "b.value"))
    request = dict(graph=exercise.graph(wrong, exercise.home), model="boxed_ok", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "type mismatch" in result["reason"], result
