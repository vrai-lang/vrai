"""A pattern restricts the choice, which still returns the complete element."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def tuple_choice(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/tuple_choice.spock"
    positive = exercise.report(source, "selected_ok")
    negative = exercise.report(source, "selected_bad")
    assert positive["outcome"] == dict(kind="ok"), positive
    assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
    assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

    exercise.run(source, "selected_ok", "verified-full", room=())
    bad = exercise.run(source, "selected_bad", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # No names are pushed here. The first element in set order still wins.
    first = exercise.mutate("first.spock", source,
        ("((k, _), v) in choices { k == self.n && v == k + 1 }", "(_, _) in choices { true }"),
        ("picked.0.1 <= 8 && picked.1 == self.n + 1", "picked == ((0, 7), 1)"))
    exercise.run(first, "selected_ok", "verified-full", cwd=exercise.home, room=())

    missing = exercise.mutate("missing.spock", source, ("v == k + 1", "v == 0"))
    fault = exercise.run(missing, "selected_ok", "refuted", cwd=exercise.home, room=())
    assert fault["failure"] == {"predicateFault": {"slot": 0}} and fault["states"] == 1, fault
