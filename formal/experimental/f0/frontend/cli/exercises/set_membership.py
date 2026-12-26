from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def set_membership(exercise: Exercise) -> None:
    """Prove a set invariant beyond finite replay and reject an update that breaks it."""
    board = "formal/experimental/f0/frontend/cli/tickets.spock"
    # The 16 publishable tickets give 65,536 reachable sets.
    result = exercise.run(board, "board", "verified-full", room=())
    assert result["engine"] == "induction", result
    broken = exercise.run(board, "broken", "refuted", room=())
    assert broken["failure"] == {"predicateFalse": {"slot": 0}}, broken

    # Check the author's strengthening directly, without invariant discovery.
    # The 15 increasing edges give 32,768 reachable sets.
    source = "formal/experimental/f0/frontend/cli/ascending.spock"
    checked = exercise.finite(exercise.sent(source, "network"))
    assert (checked["status"], checked["engine"]) == ("verified-full", "induction"), checked
    assert checked["receipt"]["invariants"] == "declared", checked
    assert checked["inductive"]["names"] == ["ascending"], checked
