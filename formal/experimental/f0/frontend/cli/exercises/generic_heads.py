"""Impl parameters denote types, never literal or member owners."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def generic_heads(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/generic_heads.spock"
    assert exercise.report(source, "m")["outcome"] == {"kind": "ok"}
    exercise.run(source, "m", "verified-full", room=())

    # Ordinary lowering would mask a reader that substitutes in value paths.
    results = {}
    for name, declared, parameter in [
        ("literal", "Foo { x: 1 }", "T { x: 1 }"),
        ("member", "Foo::bar()", "T::bar()"),
    ]:
        path = exercise.mutate(f"{name}.spock", source, (declared, parameter))
        outcome = exercise.report(str(exercise.home / path), "m")["outcome"]
        assert outcome["kind"] == "error", outcome
        graph = exercise.graph(path, exercise.home)
        results[name] = exercise.finite(dict(graph=graph, model="m", consent=False, limit=10000))
    assert all(result["status"] == "unverified" for result in results.values()), results
