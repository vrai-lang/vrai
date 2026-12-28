"""The matrix's flat model reader cannot read a nested atom assignment."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def atom_labels(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/atom_labels.spock"
    # Two distinct atom labels let both toggle states through. The jump
    # reaches the size of the set and violates the same invariant.
    for suffix, status in (("ok", "verified-full"), ("bad", "refuted")):
        model = "labelled_" + suffix
        stock = exercise.report(source, model)
        result = exercise.run(source, model, status, room=())
        if status == "refuted":
            assert stock["outcome"] == dict(kind="invariant", name="State::labelled"), stock
            assert [step["state"] for step in stock["trace"]] == [{"n": 0}, {"n": 2}], stock
            assert result["failure"] == {"predicateFalse": {"slot": 0}}, result
            assert result["states"] == len(stock["trace"]), result
        else:
            assert stock["outcome"] == dict(kind="ok"), stock
