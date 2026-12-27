"""Direct calls of top-level function literals use their declaration's scope and signature."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def function_constants(exercise: Exercise) -> None:
    source = "ci/language_coverage/fn_const.spock"
    exercise.run(source, "incremented_ok", "verified-full", room=())
    bad = exercise.run(source, "incremented_bad", "refuted", room=())
    assert bad["failure"] == {"predicateFalse": {"slot": 0}} and bad["states"] == 2, bad

    # The global amount is visible inside the function even when the caller shadows it.
    path = exercise.mutate("scope.spock", source,
                           ("const inc", "const amount: Int = 1;\nconst inc"),
                           ("fn(x) { x + 1 }", "fn(x: Int) -> Int { x + amount }"),
                           ("inc(self.n)", "let amount = 3; inc(self.n)"))
    exercise.run(path, "incremented_ok", "verified-full", cwd=exercise.home, room=())

    path = exercise.mutate("explicit.spock", source, ("fn(x)", "fn(x: Int)"))
    exercise.run(path, "incremented_ok", "verified-full", cwd=exercise.home, room=())

    for annotation in ("fn(Bool) -> Int", "fn(Int) -> Bool"):
        path = exercise.mutate("conflict.spock", source, ("fn(Int) -> Int", annotation),
                               ("fn(x)", "fn(x: Int) -> Int"))
        request = dict(graph=exercise.graph(path, exercise.home), model="incremented_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "function constant signature" in result["reason"], result
