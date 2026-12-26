from __future__ import annotations

from typing import TYPE_CHECKING

import check

if TYPE_CHECKING:
    from exercise import Exercise


def guard_lookahead(exercise: Exercise) -> None:
    """Reach the unsafe binding without enumerating the guard-free tail of init_step."""
    # The declared predicate allows Init with i = -1 and an empty sequence.
    # This obstructs induction but gives no trace from an initial state.
    request = dict(graph=exercise.graph("spock/specs/tlcmc.spock"), model="graph_7",
                   engine={"large": True}, limit=4200, consent=True)
    result = check.attempt(exercise.lean, exercise.lib, request)
    assert result["status"] == "unverified" and "binding faults" in result["reason"], result
