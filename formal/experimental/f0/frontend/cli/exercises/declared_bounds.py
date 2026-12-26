from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def declared_bounds(exercise: Exercise) -> None:
    """A conserved sum bounds both factors of a product, even for inherited declarations."""
    source = "formal/experimental/f0/frontend/cli/declared_bounds.spock"
    graph = exercise.graph(source)

    # Isolate the declared proof. The ordinary search can list all three states.
    def declared(model: str) -> dict:
        return exercise.finite(dict(graph=graph, model=model, engine={"large": True}, limit=10000, consent=False))

    safe = declared("bounded_product")
    assert safe["status"] == "verified-full" and safe["receipt"]["invariants"] == "declared", safe
    assert safe["inductive"] == dict(position=3, names=["capped", "balanced"]), safe
    exercise.run(source, "bounded_product", "verified-full", room=())
    batches = exercise.run(source, "batches", "verified-full", room=(), keep_receipt=True)
    assert batches["receipt"]["invariants"] == "declared", batches
    assert batches["engine"] == "induction" and batches["inductive"] == safe["inductive"], batches
    # The extra predicate and the assertion are both owed, even after interval propagation.
    for model, slot in [("lost_credit", 2), ("false_product", 0)]:
        failed = declared(model)
        assert failed["status"] == "unverified" and "no symbolic certificate" in failed["reason"], failed
        counter = exercise.run(source, model, "refuted")
        assert counter["failure"] == {"predicateFalse": {"slot": slot}} and counter["states"] == 2, counter
