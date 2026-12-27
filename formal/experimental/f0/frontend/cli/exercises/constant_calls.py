"""Resolve function literals after model composition, outside the caller's locals."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def constant_calls(exercise: Exercise) -> None:
    from exercise import ROOT, SLOT

    source = "ci/language_pairs/first/function_const.spock"
    local = exercise.mutate(
        "lexical.spock", source,
        ("const accept: fn(Int) -> Bool;",
         "const limit: Int = 2;\nconst accept: fn(Int) -> Bool = fn(x) { x < limit };"),
        ("    const accept = fn(x: Int) -> Bool { x < 2 };", ""),
        ("accept(self.n)", "let limit = 0; accept(self.n)"),
    )
    for path, cwd in [(source, ROOT), (local, exercise.home)]:
        for suffix, status in [("ok", "verified-full"), ("bad", "refuted")]:
            model = "function_const_" + suffix
            stock = exercise.report(str(cwd / path), model)
            result = exercise.run(path, model, status, cwd=cwd, room=())
            if suffix == "ok":
                assert stock["outcome"] == {"kind": "ok"}, stock
            else:
                assert stock["outcome"] == {"kind": "invariant", "name": "State::safe"}, stock
                assert result["failure"] == SLOT and result["states"] == len(stock["trace"]) == 2, result

    for old, new in [
        ("fn(x: Int)", "fn(x: Bool)"),
        ("-> Bool { x", "-> Int { x"),
        ("fn(x: Int)", "fn(x: Int, y: Int)"),
        ("x < 2", "x < missing"),
        ("const accept: fn(Int) -> Bool;", "const accept: fn(Int) -> Bool = fn(x) { true };"),
    ]:
        path = exercise.mutate("bad_constant.spock", source, (old, new))
        graph = exercise.graph(path, exercise.home)
        result = exercise.finite(dict(graph=graph, model="function_const_ok", consent=False, limit=10000))
        assert result["status"] == "unverified", (new, result)
