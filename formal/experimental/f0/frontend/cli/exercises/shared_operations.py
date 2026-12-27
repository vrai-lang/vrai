from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def shared_operations(exercise: Exercise) -> None:
    """A single implementation supplies two independent slots with matching operations."""
    source = "formal/experimental/f0/frontend/cli/shared_operations.spock"
    ordinary = exercise.report(source, "paired")
    assert ordinary["outcome"] == dict(kind="ok") and ordinary["distinct"] == 3, ordinary
    safe = exercise.run(source, "paired", "verified-full", room=())
    assert safe["handlers"] == [
        dict(position=0, effect="Left", handler="Counter as Left"),
        dict(position=1, effect="Right", handler="Counter as Right"),
    ], safe

    ordinary = exercise.report(source, "changed")
    assert ordinary["outcome"] == dict(kind="invariant", name="State::untouched"), ordinary
    assert [step["state"]["b"] for step in ordinary["trace"]] == [0, 1], ordinary
    failed = exercise.run(source, "changed", "refuted", room=())
    assert failed["failure"] == dict(predicateFalse=dict(slot=0)), failed
