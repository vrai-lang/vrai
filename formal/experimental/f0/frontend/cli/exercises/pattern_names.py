"""A leading underscore is part of a name. Only a lone underscore is wild."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def pattern_names(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/pattern_names.spock"
    positive = exercise.report(source, "selected_ok")
    negative = exercise.report(source, "selected_bad")
    assert positive["outcome"] == dict(kind="ok"), positive
    assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
    assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

    exercise.run(source, "selected_ok", "verified-full", room=())
    bad = exercise.run(source, "selected_bad", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # A constructor still wins over a binder, even with a leading underscore.
    variant = exercise.mutate("variant.spock", source,
        ("struct State", "type Flag = Off | _On;\nstruct State"),
        ("let _key = 99;", "let is_on = match Off { _On => true, Off => false };"),
        ("=> _key <= 1,", "=> !is_on && _key <= 1,"))
    exercise.run(variant, "selected_ok", "verified-full", cwd=exercise.home, room=())

    # A variant scrutinee still needs the binder rule after constructor
    # lookup. The outer _key would make even the first state fail.
    binder = exercise.mutate("variant-binder.spock", source,
        ("struct State", "type Flag = Off | On;\nstruct State"),
        ("let _key = 99;", "let _key = On; let flag = if self.n < 2 { Off } else { On };"),
        ("match (self.n == 0, self.n, 1)", "match flag"),
        ("(true, _key, _) | (false, _key, _) => _key <= 1,", "_key => _key == Off,"))
    for model, outcome, status in [("selected_ok", dict(kind="ok"), "verified-full"),
                                    ("selected_bad", negative["outcome"], "refuted")]:
        stock = exercise.report(str(exercise.home / binder), model)
        assert stock["outcome"] == outcome, stock
        found = exercise.run(binder, model, status, cwd=exercise.home, room=())
        if status == "refuted":
            assert found["failure"] == bad["failure"] and found["states"] == 2, found
