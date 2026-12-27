"""A range named Char cannot change the type of character and string literals."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def char_alias(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/v11/controls/own_char.spock"
    for i, (expr, good) in enumerate((
        ('let s: String = "aλ"; s[1] == \'λ\' && self.last < SIZE', True),
        ('String::from_chars([\'λ\', \'a\']) == "λa"', True),
        ('"aλ"[0] == \'λ\'', False),
    )):
        path = exercise.mutate(f"letters{i}.spock", source, ("self.last < 2", expr))
        report = exercise.report(str(exercise.home / path), "large_letter")
        assert report["outcome"]["kind"] == ("ok" if good else "invariant"), report
        exercise.run(path, "large_letter", "verified-full" if good else "refuted", cwd=exercise.home, room=())

    path = exercise.mutate("bad.spock", source, ("self.last < 2", "self.last == 'a'"))
    request = dict(graph=exercise.graph(path, exercise.home), model="large_letter", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "operand types" in result["reason"], result

    path = exercise.mutate("copy.spock", source,
                           ("struct State {", "fn keep<T>(x: T) -> T { x }\nstruct State {"),
                           ("self.last < 2", "keep('a') == 'a'"))
    request = dict(graph=exercise.graph(path, exercise.home), model="large_letter", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "shadowed Char type" in result["reason"], result
