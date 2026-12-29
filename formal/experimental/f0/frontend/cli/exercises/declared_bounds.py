from __future__ import annotations

from hashlib import sha256
import json
from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def declared_bounds(exercise: Exercise) -> None:
    """Permuting the inherited bounds preserves induction but renumbers the failing predicate."""
    from exercise import CONSENT

    fixture = "formal/experimental/f0/frontend/cli/declared_bounds.spock"
    # Keep the same path for both requests. Only the inherited list changes.
    name = "declared-order.spock"
    source = str(exercise.home / exercise.mutate(name, fixture))

    def check_order(names: list[str], balanced_slot: int) -> dict:
        graph = exercise.graph(source)
        listing = dict(position=3, names=names)

        # Isolate the declared proof. The ordinary search can list all three states.
        def declared(model: str) -> dict:
            return exercise.finite(dict(graph=graph, model=model, engine={"large": True}, limit=10000, consent=False))

        safe = declared("bounded_product")
        assert safe["status"] == "verified-full" and safe["receipt"]["invariants"] == "declared", safe
        assert safe["inductive"] == listing, safe
        exercise.run(source, "bounded_product", "verified-full", room=())

        # Keep the default check. The capture and tampering helpers also pass CONSENT.
        batches = exercise.run(source, "batches", "verified-full", room=(), keep_receipt=True)
        proof = exercise.run(source, "batches", "verified-full", CONSENT, keep_receipt=True)
        for result in (batches, proof):
            assert result["engine"] == "induction" and result["inductive"] == listing, result
            assert result["receipt"]["invariants"] == "declared", result
        assert proof["receipt"]["request"] == sha256(exercise.request(source, "batches")).hexdigest(), proof

        # At (1, 0, 0) both caps and the product still hold. Only the sum has changed.
        leak = exercise.report(source, "lost_credit")
        assert leak["outcome"] == dict(kind="invariant", name="State::balanced") and not leak["unchecked"], leak
        trace = [
            dict(action=None, args=[], state=dict(left=0, right=2, batch=0)),
            dict(action="State::leak", args=[], state=dict(left=1, right=0, batch=0)),
        ]
        assert json.dumps(leak["trace"], sort_keys=True) == json.dumps(trace, sort_keys=True), leak

        # Failure to prove either obligation is inconclusive. Require separate finite witnesses.
        results = {"batches": batches, "consented": proof}
        for model, slot in [("lost_credit", balanced_slot), ("false_product", 0)]:
            failed = declared(model)
            assert failed["status"] == "unverified" and "no symbolic certificate" in failed["reason"], failed
            assert "receipt" not in failed, failed
            counter = exercise.run(source, model, "refuted", keep_receipt=True)
            assert counter["engine"] == "finite" and counter["states"] == 2, counter
            assert counter["inductive"] == listing, counter
            assert predicate_false(counter["failure"], slot), counter
            results[model] = counter
            print(model, "declared", json.dumps(failed), flush=True)
        print(json.dumps(dict(ordinary=leak, installed=results)), flush=True)
        return results

    def predicate_false(failure: dict, slot: int) -> bool:
        # Python compares True equal to 1 and False equal to 0.
        return failure == {"predicateFalse": {"slot": slot}} and type(failure["predicateFalse"]["slot"]) is int

    before = check_order(["capped", "balanced"], 2)
    exercise.mutate(name, fixture, ("inductive = [State::capped, State::balanced];",
                                    "inductive = [State::balanced, State::capped];"))
    after = check_order(["balanced", "capped"], 1)
    for model in before:
        assert before[model]["receipt"]["request"] != after[model]["receipt"]["request"], model
    assert not predicate_false({"predicateFalse": {"slot": True}}, 1)
    assert not predicate_false({"predicateFalse": {"slot": False}}, 0)
    exercise.tampered("pre-swap induction receipt", f"result['receipt'] = {before['consented']['receipt']!r}",
                      "stale receipt", source, "batches")
    exercise.tampered("pre-swap inductive listing", "result['inductive']['names'].reverse()",
                      "inductive scope drift", source, "batches")
