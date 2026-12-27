from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def handler_spec_positions(exercise: Exercise) -> None:
    """A local spec occupies one source position, even though it supplies both init and next."""
    from exercise import CONSENT_REQUIRED

    source = "formal/experimental/f0/frontend/cli/handler_spec_positions.spock"
    graph = exercise.graph(source)
    for model in ("constrained_before_spec", "constrained_after_spec", "projected_after_spec"):
        ordinary = exercise.report(source, model)
        assert ordinary["outcome"] == dict(kind="ok") and ordinary["distinct"] == 2, ordinary

    def finite(model: str, consent: bool = False) -> dict:
        return exercise.finite(dict(graph=graph, model=model, consent=consent, limit=4200))

    before = finite("constrained_before_spec")
    after = finite("constrained_after_spec")
    denied = finite("projected_after_spec")
    allowed = finite("projected_after_spec", True)
    for result, index in ((before, 1), (after, 3)):
        assert result["status"] == "verified-full-constrained", (before, after, denied, allowed)
        assert result["scope"] == dict(constraints=[["constraints", index]], omitted=[], pending=[]), result
    assert denied["status"] == "unverified" and denied["reason"].startswith(CONSENT_REQUIRED), denied
    assert allowed["status"] == "verified-projected", allowed
    assert denied["scope"] == allowed["scope"] == dict(omitted=[["properties", 3]], constraints=[], pending=[])
