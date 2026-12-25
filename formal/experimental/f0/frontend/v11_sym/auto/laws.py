"""Linear laws that every state of a sample satisfies, as candidates.

The numbers of a state are its integers, the sizes of its sets and sequences, its Booleans, and for a map from an index the sum of its integers
or how many of its entries have a value. A law is an equation between a few of them, from the affine hull of the sample, or an
order or a bound of single ones. That the sample satisfies it proves nothing. A law stays a candidate only as long as the writer
finds no step that loses it.
"""
import sys
from dataclasses import dataclass
from fractions import Fraction
from math import lcm
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from language import BOOL, INT, NAT, RANGE, SEQ, SET, TRUE, Seen  # noqa: E402
from syntax import Node, Written  # noqa: E402

WIDE = 6  # terms of one equation
STEEP = 8  # the greatest factor in one


@dataclass(frozen=True)
class Term:
    """A number of a state: the sum over these observations of their value, or of whether they have the value `of`. The sizes
    of `Written.sized` come after the observations."""
    seen: tuple[int, ...]
    of: Any = None
    free: bool = False  # its type gives it no bound


def numbers(w: Written) -> list[Seen]:
    return [*w.observations, *getattr(w, "sized", [])]


def terms(w: Written, most: int) -> list[Term]:
    """The numbers of a state, in the order of its type."""
    families: dict[Any, list[int]] = {}
    for i, o in enumerate(numbers(w)):
        # Entries of one map, and elements of one set, belong together.
        keyed = [k for k, (kind, _, _) in enumerate(o.path) if kind == "at"]
        if len(keyed) > 1 or keyed and o.member is not None:
            continue
        path = tuple((kind, None if kind == "at" else x) for kind, x, _ in o.path)
        families.setdefault((path, o.member is not None, o.type), []).append(i)
    found: list[Term] = []
    for (path, member, t), seen in families.items():
        mapped = any(kind == "at" for kind, _ in path)
        if t[0] in (INT, NAT, RANGE, SEQ, SET):
            found.append(Term(tuple(seen), free=t[0] in (INT, NAT)))
        elif t[0] == BOOL:
            found.append(Term(tuple(seen), TRUE))
        elif mapped:
            # The counts of all values add up to the number of keys, so the last one says nothing new.
            found += [Term(tuple(seen), v) for v in (w.values(t) or [])[:-1]]
    return found[:most]


def number(t: Term, look: tuple[Any, ...]) -> int:
    return sum(look[i] if t.of is None else int(look[i] == t.of) for i in t.seen)


def said(w: Written, t: Term) -> Node:
    """The term as an expression."""
    s, seen = w.syntax, [numbers(w)[i] for i in t.seen]
    if t.of is None:
        return s.join("Add", [s.size(w.seen(o, {})) if o.type[0] in (SEQ, SET) else w.seen(o, {}) for o in seen])
    if seen[0].member is not None:
        return s.size(w.place_(seen[0], {}))
    key = next(((x, u) for kind, x, u in seen[0].path if kind == "at"), None)
    if key is None:
        return s.expr({"If": {"cond": w.seen(seen[0], {}), "then": s.block(s.integer(1)),
                              "otherwise": s.expr({"Block": s.block(s.integer(0))})}})
    x, u = key
    names = {(u, x): "k"}
    e = w.seen(seen[0], names)
    return s.size(s.chosen("k", w.domain(u), e if t.of == TRUE else s.two("Eq", e, w.value(t.of, seen[0].type, {}))))


def sayable(w: Written, t: Term) -> bool:
    """A key has to be an element of an index type to be a variable, and a value may have none that has no name."""
    o = numbers(w)[t.seen[0]]
    keys = [(x, u) for kind, x, u in o.path if kind == "at"]
    if t.of is None and any(u[0] != RANGE for _, u in keys):
        return False
    whole = all(u in w.indices and len(t.seen) == len(w.values(u) or []) for _, u in keys)
    return whole and (t.of is None or not any(e[0][0] != RANGE for e in w.inside(t.of, o.type)))


def hull(rows: list[list[int]]) -> list[list[int]]:
    """Whole coefficients [a1 .. an, k] with a . x = k for every row, in reduced echelon form from the last term back."""
    n = len(rows[0])
    span: list[list[Fraction]] = []  # differences to the first row, reduced
    for row in rows[1:]:
        v = [Fraction(a - b) for a, b in zip(row, rows[0], strict=True)]
        for b in span:
            lead = next(i for i, x in enumerate(b) if x)
            if v[lead]:
                v = [x - v[lead] * y for x, y in zip(v, b, strict=True)]
        lead = next((i for i, x in enumerate(v) if x), None)
        if lead is None:
            continue
        v = [x / v[lead] for x in v]
        span = [[x - b[lead] * y for x, y in zip(b, v, strict=True)] if b[lead] else b for b in span] + [v]
        if len(span) == n:
            return []
    leads = {next(i for i, x in enumerate(b) if x): b for b in span}
    found = []
    for free in range(n):
        if free in leads:
            continue
        # The equation that says what this term is, by the terms that vary with it.
        a = [Fraction(0)] * n
        a[free] = Fraction(1)
        for lead, b in leads.items():
            a[lead] = -b[free]
        scale = lcm(*(x.denominator for x in a))
        whole = [int(x * scale) for x in a]
        found.append([*whole, sum(x * y for x, y in zip(whole, rows[0], strict=True))])
    return found


def equation(w: Written, ts: list[Term], law: list[int]) -> Node:
    """The terms with positive factors on one side and the others on the other."""
    s, (*a, k) = w.syntax, law
    side = lambda sign: [said(w, t) if abs(c) == 1 else s.two("Mul", s.integer(abs(c)), said(w, t))
                         for t, c in zip(ts, a, strict=True) if c * sign > 0]
    left, right = side(1), side(-1)
    (right if k > 0 else left).append(s.integer(abs(k))) if k else None
    return s.two("Eq", s.join("Add", left or [s.integer(0)]), s.join("Add", right or [s.integer(0)]))


def laws(w: Written, looks: list[tuple[Any, ...]], most_terms: int, most: int) -> list[tuple[str, Node]]:
    """Candidates with what each is, equations first."""
    ts = [t for t in terms(w, most_terms) if sayable(w, t)]
    rows = [list(r) for r in dict.fromkeys(tuple(number(t, x) for t in ts) for x in looks)]
    if not ts or len(rows) < 2:
        return []
    s, found = w.syntax, []
    for law in hull(rows):
        used = [c for c in law[:-1] if c]
        if len(used) <= WIDE and max(map(abs, used)) <= STEEP:
            found.append((f"equation {law}", equation(w, ts, law)))
    columns = list(zip(*rows, strict=True))
    for i, (t, xs) in enumerate(zip(ts, columns, strict=True)):
        if t.free and min(xs) < max(xs):
            found.append((f"lower {i} {min(xs)}", s.two("Ge", said(w, t), s.integer(min(xs)))))
            found.append((f"upper {i} {max(xs)}", s.two("Le", said(w, t), s.integer(max(xs)))))
    for i, xs in enumerate(columns):
        for j, ys in enumerate(columns):
            # An order that the bounds of both do not give already.
            if i != j and max(xs) > min(ys) and all(x <= y for x, y in zip(xs, ys, strict=True)):
                found.append((f"order {i} {j}", s.two("Le", said(w, ts[i]), said(w, ts[j]))))
    return found[:most]


__all__ = ["Seen", "Term", "hull", "laws", "number", "terms"]
