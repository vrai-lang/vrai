from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def client_effect(exercise: Exercise) -> None:
    """A state can implement an effect that this model never binds or uses."""
    cases = "spock/crates/spock_types/tests/typed_cases"
    for name, count in (("s_ok", 2), ("ok_s_alias", 1)):
        source = f"{cases}/{name}.spock"
        ordinary = exercise.report(source, "m")
        assert ordinary["outcome"] == dict(kind="ok") and ordinary["distinct"] == count, ordinary
        result = exercise.run(source, "m", "verified-full", room=())
        assert result["handlers"] == [dict(position=0, effect="Net", handler="Bag")], result

    broken = exercise.mutate(
        "client_counter.spock", f"{cases}/s_ok.spock",
        ("net: a }", "net: a, n: 1 }"),
        ("action step(self)", "fn zero(self) -> Bool { self.n == 0 }\n    action step(self)"),
        ("model m {", "model m { invariants = [State::zero];"),
    )
    ordinary = exercise.report(str(exercise.home / broken), "m")
    assert ordinary["outcome"] == dict(kind="invariant", name="State::zero"), ordinary
    assert [step["state"]["n"] for step in ordinary["trace"]] == [0, 1], ordinary
    failed = exercise.run(broken, "m", "refuted", cwd=exercise.home, room=())
    # The range check for the bag's bounded nodes precedes State::zero.
    assert failed["failure"] == dict(predicateFalse=dict(slot=1)) and failed["states"] == 2, failed
