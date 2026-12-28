"""Compare symbolic wraparound with the engine over a full 16-bit cycle."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def wrapping(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/wrapping.spock"
    full = exercise.report(source, "sequence")
    assert full["outcome"] == {"kind": "ok"} and full["distinct"] == 65536 and not full["unchecked"], full
    bad = exercise.report(source, "reuse")
    assert bad["outcome"] == {"kind": "invariant", "name": "State::no_reuse"}, bad
    assert [step["state"]["seq"] for step in bad["trace"]] == [65535, 0], bad
    result = exercise.run(source, "sequence", "verified-full", room=())
    assert result["engine"] == "induction", result

    # Require the symbolic route to refuse the broken invariant even without a trace.
    refused = exercise.finite(dict(graph=exercise.graph(source), model="reuse",
                                   engine={"large": True}, limit=10000, consent=False))
    assert refused["status"] == "unverified" and "receipt" not in refused, refused
    counter = exercise.run(source, "reuse", "refuted", room=())
    # The range check for seq takes slot zero.
    assert counter["states"] == 2 and counter["failure"] == {"predicateFalse": {"slot": 1}}, counter
