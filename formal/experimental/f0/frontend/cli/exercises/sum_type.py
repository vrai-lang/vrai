"""A sum preserves Nat only for natural summands."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def sum_type(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/sum_type.spock"
    signed = exercise.mutate(
        "signed_sum.spock", source, ("impl Nat", "impl Int"), ("i.to_nat()", "i"),
    )
    for path in (exercise.mutate("natural_sum.spock", source), signed):
        entry = str(exercise.home / path)
        positive = exercise.report(entry, "selected_ok")
        negative = exercise.report(entry, "selected_bad")
        assert positive["outcome"] == dict(kind="ok"), positive
        assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
        assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

        exercise.run(path, "selected_ok", "verified-full", cwd=exercise.home, room=())
        bad = exercise.run(path, "selected_bad", "refuted", cwd=exercise.home, room=())
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad
