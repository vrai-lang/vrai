"""Eventual stability on a constrained table above the product search limit."""

from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def confined_stability(exercise: Exercise) -> None:
    from exercise import CONSENT, within

    source = exercise.mutate(
        "wide_stability.spock", "formal/experimental/f0/frontend/v11_stabilization/controls.spock",
        ("init() -> State { State { x: 0 } }", "init() -> State { any x in 0..513 { State { x } } }"),
        ("self.x <= 3", "self.x < 513"),
    )

    def run(model: str, status: str) -> dict:
        return exercise.run(source, model, status, CONSENT, cwd=exercise.home, room=())

    # There is a shortcut from 0 to 3. A shortest path to a fair stutter
    # would not decrease on every change. The reset is filtered out here.
    good = run("filtered", "verified-full-constrained")
    assert within(good) == [("live live live", True)] and not good["scope"]["omitted"], good
    assert exercise.stated[source, "filtered"] == "ConfinedStatementV11.Claim"
    for model in ("cycle", "intermittent", "missing"):
        run(model, "refuted")
