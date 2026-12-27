"""The engine chooses rationals by value, also inside records and map keys."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def rational_order(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/v11/controls/rationals.spock"
    for name, kind in (("least", "invariant"), ("ordered", "ok"), ("wrong_key", "invariant")):
        report = exercise.report(source, name)
        assert report["outcome"]["kind"] == kind, report
    exercise.run(source, "least", "refuted", room=())
    exercise.run(source, "ordered", "verified-full", room=())
    exercise.run(source, "wrong_key", "refuted", room=())

    # Former refusal controls. These types should now load through records,
    # options and variants, and in inferred literals as well as declarations.
    types = "formal/experimental/f0/frontend/v11/controls/types.spock"
    for i, (model, old, new) in enumerate((
        ("elements", "struct Box { r: Int }", "struct Box { r: Rational }"),
        ("elements", "struct Crate { box: Box }", "struct Crate { box: Frac }"),
        ("elements", "Low(Int)", "Low(Rational)"),
        ("literals", "[Frac { r: Rational::new(1, 2) }]", "{Frac { r: Rational::new(1, 2) }}"),
        ("literals", "{ 1 -> Frac { r: Rational::new(1, 2) } }", "{ Frac { r: Rational::new(1, 2) } -> 1 }"),
    )):
        path = exercise.mutate(f"ordered{i}.spock", types, (old, new))
        exercise.run(path, model, "verified-full", cwd=exercise.home, room=())
