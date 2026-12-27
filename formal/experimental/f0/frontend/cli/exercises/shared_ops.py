"""One implementation supplies the operations of two independent effect fields."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def shared_ops(exercise: Exercise) -> None:
    from exercise import SLOT

    source = "formal/experimental/f0/frontend/cli/shared_ops.spock"
    for path, model in (("tools/surface/cases/case0213_ok_two_ifaces.spock", "m"),
                        (source, "together")):
        ordinary = exercise.report(path, model)
        assert ordinary["outcome"]["kind"] == "ok", ordinary
        result = exercise.run(path, model, "verified-full", room=())
        assert len({binding["handler"] for binding in result["handlers"]}) == 2, result

    ordinary = exercise.report(source, "apart")
    assert ordinary["outcome"]["kind"] == "invariant", ordinary
    bad = exercise.run(source, "apart", "refuted", room=())
    assert bad["failure"] == SLOT and bad["states"] == len(ordinary["trace"]) == 2, bad

    # Matching names alone cannot authorize an operation with the wrong result.
    path = exercise.mutate("wrong_return.spock", source,
                           ("action flip(self) -> (Self, Bool);\n}\n\nstruct Switch",
                            "action flip(self) -> (Self, Int);\n}\n\nstruct Switch"))
    graph = exercise.graph(path, exercise.home)
    result = exercise.finite(dict(graph=graph, model="together", consent=False, limit=10000))
    assert result["status"] == "unverified" and "signature of flip" in result["reason"], result
