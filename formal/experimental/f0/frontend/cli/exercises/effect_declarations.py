from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def effect_declarations(exercise: Exercise) -> None:
    """Protected types in unused declarations leave the model and its checks intact."""
    cases = "spock/crates/spock_types/tests/effect_cases"
    for name in ("const_set_iface", "fn_param_iface", "other_action_returns_carrier", "variant_payload_carrier"):
        source = f"{cases}/ok_t_{name}.spock"
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"]["kind"] == "ok" and ordinary["distinct"] == 2, ordinary
        result = exercise.run(source, "m", "verified-full", room=())
        assert result["handlers"] == [dict(position=0, effect="Net", handler="Bag")], result

    # One send changes n. Check the same invariant before and after tightening it.
    for bound, outcome, status in [(1, "ok", "verified-full"), (0, "invariant", "refuted")]:
        edited = exercise.mutate(
            f"effect-declaration-{bound}.spock", f"{cases}/ok_t_const_set_iface.spock",
            ("impl State {", f"impl State {{ fn low(self) -> Bool {{ self.n <= {bound} }}"),
            ("State { ..self, net }", "State { ..self, net, n: 1 }"),
            ("next = State::step;", "next = State::step; invariants = [State::low];"))
        source = str(exercise.home / edited)
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"]["kind"] == outcome, ordinary
        result = exercise.run(source, "m", status, room=())
        if status == "refuted":
            assert "predicateFalse" in result["failure"] and result["states"] == 2, result
