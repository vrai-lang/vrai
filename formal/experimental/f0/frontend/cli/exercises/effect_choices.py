from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def effect_choices(exercise: Exercise) -> None:
    """Every branch after an operation must count, including a failing one."""
    cases = "spock/crates/spock_types/tests"
    one_of = f"{cases}/effect_cases/ok_c_one_of_literal.spock"
    for source, states in [
        (f"{cases}/effect_cases/ok_c_any_literal.spock", 3),
        (f"{cases}/effect_cases/ok_c_any_type.spock", 3),
        (one_of, 3),
        (f"{cases}/typed_cases/q11_any_dup.spock", 5),
    ]:
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"]["kind"] == "ok" and ordinary["distinct"] == states, ordinary
        result = exercise.run(source, "m", "verified-full", room=())
        assert result["handlers"] == [dict(position=0, effect="Net", handler="Bag")], result

    # The second branch alone violates the added invariant.
    edited = exercise.mutate("effect-choice.spock", one_of,
                             ("impl State {", "impl State { fn low(self) -> Bool { self.n < 2 }"),
                             ("next = State::step;", "next = State::step; invariants = [State::low];"))
    source = str(exercise.home / edited)
    assert exercise.report(source, "m")["outcome"]["kind"] == "invariant"
    failed = exercise.run(source, "m", "refuted", room=())
    assert "predicateFalse" in failed["failure"] and failed["states"] == 2, failed

    # Both perform a receive and then choose from an empty named type.
    commit = "spock/crates/spock_engine/tests/effect_reduce/commit.spock"
    for model in ("once", "gap"):
        ordinary = exercise.report(commit, model)
        assert ordinary["outcome"]["kind"] == "error" and ordinary["distinct"] > 0, ordinary
        refused = exercise.run(commit, model, "unverified", room=())
        assert "a choice after an operation" in refused["reason"], refused
