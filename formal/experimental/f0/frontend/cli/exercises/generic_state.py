"""Read generic state methods with the type arguments selected by the model."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def generic_state(exercise: Exercise) -> None:
    from exercise import SLOT

    source = "formal/experimental/f0/frontend/cli/generic_state.spock"
    ring = "tools/surface/cases/case0238_g_generic_state_root.spock"
    for path, model in ((ring, "m"), (source, "same")):
        assert exercise.report(path, model)["outcome"]["kind"] == "ok"
        exercise.run(path, model, "verified-full", room=())
    ordinary = exercise.report(source, "different")
    assert ordinary["outcome"]["kind"] == "invariant", ordinary
    result = exercise.run(source, "different", "refuted", room=())
    assert result["failure"] == SLOT and result["states"] == len(ordinary["trace"]) == 2, result

    # A same-named method on another instantiation cannot fill a state slot.
    for method in ("keep", "equal"):
        path = exercise.mutate(f"mixed_{method}.spock", source,
                               (f"Pair::<Key>::{method}", f"Pair::<Bool>::{method}"))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model="same", consent=False, limit=10000))
        assert result["status"] == "unverified" and "generics:" in result["reason"], result
