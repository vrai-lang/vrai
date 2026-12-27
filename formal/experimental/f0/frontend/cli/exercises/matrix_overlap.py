"""Additional pairs for IDs already exercised in the language matrix."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def matrix_overlap(exercise: Exercise) -> None:
    # Keep the independent witnesses without registering a second score for any ID.
    for stem, target in (
        ("actions", "stored"),       # Stmt.Let
        ("quotes", "invoiced"),     # Item.Struct
        ("quotes", "applied"),      # Item.Impl
        ("quotes", "recomputed"),   # derived-field
        ("quotes", "charged"),      # SelfMode.Move
        ("quotes", "affordable"),   # SelfMode.Borrow
    ):
        source = f"ci/language_coverage/{stem}.spock"
        for suffix, status in (("ok", "verified-full"), ("bad", "refuted")):
            model = f"{target}_{suffix}"
            stock = exercise.report(source, model)
            result = exercise.run(source, model, status, room=())
            if status == "refuted":
                assert stock["outcome"] == dict(kind="invariant", name=f"State::{target}"), stock
                assert [step["state"] for step in stock["trace"]] == [{"n": 0}, {"n": 2}], stock
                assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
                assert result["states"] == 2, result
            else:
                assert stock["outcome"] == dict(kind="ok"), stock
