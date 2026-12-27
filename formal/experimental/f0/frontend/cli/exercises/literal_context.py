"""A rational annotation does not type the operands of a separate arithmetic operation."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def literal_context(exercise: Exercise) -> None:
    source = "ci/language_coverage/decimal.spock"
    # A sign next to the literal belongs to it. A separate negation can
    # instead act on an already rational operand.
    for i, expr in enumerate(("-0.5", "-(Rational::new(1, 2))", "-0.25 + Rational::new(-1, 4)")):
        path = exercise.mutate(f"debit{i}.spock", source, ("-0.5", expr))
        exercise.run(path, "discounted_ok", "verified-full", cwd=exercise.home, room=())
        exercise.run(path, "discounted_bad", "refuted", cwd=exercise.home, room=())

    # Ordinary lowering rejects these before proof search. Check the same
    # boundary directly on the surface graph, without the engine's refusal.
    for i, expr in enumerate(("- 0.5", "--0.5", "-(0.5)", "0.1 + 0.2",
                              "(- 0.5) == Rational::new(-1, 2)", "(--0.5) == Rational::new(1, 2)")):
        if "==" in expr:
            edit = ("self.n.to_rational() + debit <= Rational::new(1, 2)", expr)
        else:
            edit = ("-0.5", expr)
        name = exercise.mutate(f"wrong-context{i}.spock", source, edit)
        path = str(exercise.home / name)
        assert exercise.report(path, "discounted_ok")["outcome"]["kind"] == "error", expr
        request = dict(graph=exercise.graph(path), model="discounted_ok", consent=False, limit=10000)
        result = exercise.finite(request)
        gap = "operand types" if "==" in expr else "type mismatch"
        assert result["status"] == "unverified" and gap in result["reason"], (expr, result)
