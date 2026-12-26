from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def client_states(exercise: Exercise) -> None:
    """A bound action moves its handlers and can also give the caller data."""
    cases = "spock/crates/spock_types/tests"
    pair = f"{cases}/typed_cases/ok_two_ret.spock"
    for source in [
        f"{cases}/effect_cases/ok_t_action_pair.spock",
        f"{cases}/effect_cases/ok_t_fn_ret_carrier.spock",
        f"{cases}/typed_cases/ok_alias_bind.spock",
        pair,
    ]:
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"]["kind"] == "ok" and ordinary["distinct"] == 2, ordinary
        result = exercise.run(source, "m", "verified-full", room=())
        assert result["handlers"] == [dict(position=0, effect="Net", handler="Bag")], result

    # Use the data returned alongside the state, then exercise an operation
    # on the moved state in the unbounded counter. Each fails at its own step.
    counter = f"{cases}/typed_cases/ok_bind_then_op.spock"
    for original, bound in [(pair, 1), (counter, 2)]:
        name = exercise.mutate(
            f"client-state-{bound}.spock", original,
            ("impl State {", f"impl State {{ fn low(self) -> Bool {{ self.n < {bound} }}"),
            ("next = State::step;", "next = State::step; invariants = [State::low];"),
        )
        source = str(exercise.home / name)
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"]["kind"] == "invariant" and len(ordinary["trace"]) == bound + 1, ordinary
        result = exercise.run(source, "m", "refuted", room=())
        assert "predicateFalse" in result["failure"] and result["states"] == bound + 1, result
