"""Check alias arguments, scope and failures independently of Rust lowering."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def type_aliases(exercise: Exercise) -> None:
    source = "ci/language_coverage/aliases.spock"
    # The same name denotes a parameter in Tagged and a global alias in Flag.
    scoped = exercise.mutate("scope.spock", source, (
        "type Tagged<T> = Reversed<T, Bool>;",
        "type T = Bool; type Flag = T; type Tagged<T> = Reversed<T, Flag>;",
    ))
    exercise.run(scoped, "tagged_ok", "verified-full", cwd=exercise.home, room=())
    exercise.run(scoped, "tagged_bad", "refuted", cwd=exercise.home, room=())

    # The raw graph still reaches the Lean reader when ordinary lowering rejects it.
    for i, (old, new, reason) in enumerate((
        ("Tagged<Int>", "Tagged<Int, Bool>", "type alias arity"),
        ("Reversed<A, B>", "Reversed<A, A>", "ambiguous declaration"),
        ("Reversed<T, Bool>", "Tagged<T>", "type"),
        ("Reversed<T, Bool>", "Reversed<T, Missing>", "type"),
    )):
        path = exercise.mutate(f"invalid_alias{i}.spock", source, (old, new))
        request = dict(graph=exercise.graph(path, exercise.home), model="tagged_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and reason in result["reason"], result
