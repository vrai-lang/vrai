"""A value and a call may use the same name in the same expression."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def call_names(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/call_names.spock"
    # Using the free function for the closure case would miss the violation at two.
    local = exercise.mutate(
        "call_closure.spock", source,
        ("let bump = self.n;", "let bump = fn(x: Int) { x + 2 };"),
        ("bump(bump) <= 2", "bump(self.n) <= 3"),
    )
    for path in (exercise.mutate("call_value.spock", source), local):
        entry = str(exercise.home / path)
        positive = exercise.report(entry, "selected_ok")
        negative = exercise.report(entry, "selected_bad")
        assert positive["outcome"] == dict(kind="ok"), positive
        assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
        assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

        good = exercise.run(path, "selected_ok", "verified-full", cwd=exercise.home, room=())
        bad = exercise.run(path, "selected_bad", "refuted", cwd=exercise.home, room=())
        if path == local:
            generated = dict(copies=[], idle=[], generated=["Fn?0", "apply?0"])
            assert good["generics"] == bad["generics"] == generated, (good, bad)
        else:
            assert "generics" not in good and "generics" not in bad, (good, bad)
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    missing = exercise.mutate("call_missing.spock", source, ("fn bump(", "fn other("))
    graph = exercise.graph(missing, exercise.home)
    result = exercise.finite(dict(graph=graph, model="selected_ok", consent=False, limit=10000))
    assert result["status"] == "unverified" and "gap: call" in result["reason"], result
