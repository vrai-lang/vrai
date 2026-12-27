"""A source-defined Rational is a record. Built-in conversions still produce reduced values."""
from __future__ import annotations

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from exercise import Exercise


def rational_names(exercise: Exercise) -> None:
    source = "formal/experimental/f0/frontend/v11/controls/own_rational.spock"
    predicate = "self.sum.den == 2"
    methods = """impl Rational {
        fn new(num: Int, den: Int) -> Rational { Rational { num: num, den: den } }
        fn from_int(n: Int) -> Rational { Rational::new(n * 2, 2) }
    """
    for index, (expr, good) in enumerate((
        ("Rational::new(2, 4) != HALF && Rational::from_int(1).den == 2", True),
        ("self.sum.num.to_rational().num() == self.sum.num", True),
        ("0.5 + 0.25 == 0.75", True),
        ("Rational::new(2, 4) == HALF", False),
        ("self.sum.num.to_rational() < 4.0", False),
    )):
        path = exercise.mutate(f"both{index}.spock", source, ("impl Rational {", methods), (predicate, expr))
        report = exercise.report(str(exercise.home / path), "halves")
        assert report["outcome"]["kind"] == ("ok" if good else "invariant"), report
        exercise.run(path, "halves", "verified-full" if good else "refuted", cwd=exercise.home, room=())

    # Equal field names and values do not make the builtin assignable to the record.
    for i, expr in enumerate(("(1).to_rational()", "0.5")):
        path = exercise.mutate(f"wrong{i}.spock", source, ("sum: HALF,", f"sum: {expr},"))
        request = dict(graph=exercise.graph(path, exercise.home), model="halves", consent=False, limit=10000)
        result = exercise.finite(request)
        assert result["status"] == "unverified" and "type mismatch" in result["reason"], result

    # A generated copy needs an unambiguous spelling for its inferred parameter.
    path = exercise.mutate("copy.spock", source,
                           ("struct State {", "fn keep<T>(x: T) -> T { x }\nstruct State {"),
                           (predicate, "keep(self.sum.num.to_rational()) == 1.0"))
    request = dict(graph=exercise.graph(path, exercise.home), model="halves", consent=False, limit=10000)
    result = exercise.finite(request)
    assert result["status"] == "unverified" and "shadowed Rational type" in result["reason"], result
