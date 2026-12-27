from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def handler_choice(exercise: Exercise) -> None:
    """The same send actions preserve State::whole with a bag but can lose a message with a slot."""
    source = "formal/experimental/f0/frontend/v11/controls/handle/post.spock"
    clock = dict(position=1, effect="Clock", handler="Wrap")

    ordinary = exercise.report(source, "bag")
    assert ordinary["outcome"] == dict(kind="ok") and not ordinary["unchecked"], ordinary
    safe = exercise.run(source, "bag", "verified-full", room=())
    assert exercise.stated[source, "bag"] == "ComposeStatementV11.Claim"
    assert safe["handlers"] == [clock, dict(position=3, effect="Net", handler="Bag")], safe

    ordinary = exercise.report(source, "slot_loses")
    assert ordinary["outcome"] == dict(kind="invariant", name="State::whole"), ordinary
    assert [step["state"]["lost"] for step in ordinary["trace"]] == [0, 0, 1], ordinary
    failed = exercise.run(source, "slot_loses", "refuted", room=())
    assert exercise.stated[source, "slot_loses"] == "ComposeStatementV11.Claim"
    assert failed["handlers"] == [dict(position=0, effect="Net", handler="Slot"), clock], failed
    # The range check and State::few precede State::whole.
    assert failed["failure"] == dict(predicateFalse=dict(slot=2)) and failed["states"] == 3, failed
