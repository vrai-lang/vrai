"""The expression that supplies the type to its siblings keeps its own context."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def sibling_context(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/cli/sibling_context.spock"
    sequence = "[None, Option::Some(self.n), Some(3)]"
    ordered = "values[0] == None && values[1] != Some(2) && values[2] == Some(3)"

    # The first arm must still win at zero even though the second supplies the type.
    for name, expression, test in (
        ("sequence", sequence, ordered),
        ("set", "{None, Option::Some(self.n)}", "!(Some(2) in values)"),
        ("table", "{0 -> Option::Some(self.n), 1 -> None}", "values[1] == None && values[0] != Some(2)"),
        ("arms", "match self.n { 0 => None, x => Option::Some(x) }", "values == None || values == Some(1)"),
    ):
        path = exercise.mutate(f"sibling_{name}.spock", source, (sequence, expression), (ordered, test))
        entry = str(exercise.home / path)
        positive = exercise.report(entry, "selected_ok")
        negative = exercise.report(entry, "selected_bad")
        assert positive["outcome"] == dict(kind="ok"), positive
        assert negative["outcome"] == dict(kind="invariant", name="State::selected"), negative
        assert [step["state"] for step in negative["trace"]] == [{"n": 0}, {"n": 2}], negative

        exercise.run(path, "selected_ok", "verified-full", cwd=exercise.home, room=())
        bad = exercise.run(path, "selected_bad", "refuted", cwd=exercise.home, room=())
        assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    wrong = exercise.mutate("sibling_type.spock", source, ("Some(3)];", "Some(true)];"))
    graph = exercise.graph(wrong, exercise.home)
    result = exercise.finite(dict(graph=graph, model="selected_ok", consent=False, limit=10000))
    assert result["status"] == "unverified" and "element types" in result["reason"], result
