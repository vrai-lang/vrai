"""Linear and conditional laws that every state of a sample satisfies, as candidates.

The numbers of a state are its integers, the sizes of its sets and sequences, its Booleans, and for a map from an index the sum of its integers
or how many of its entries have a value. A law is an equation between a few of them, from the affine hull of the sample, or an
order of two. Bounds are not from the sample: see `bounds.py`. That the sample satisfies it proves nothing. A law stays a candidate only as long as the writer
finds no step that loses it.
"""
import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from bounds import families, names  # noqa: E402
from guards import midpoints  # noqa: E402
from language import BOOL, DATA, INT, NAT, RANGE, SEQ, SET, TRUE, Literal, Seen  # noqa: E402
from syntax import Node, Written  # noqa: E402

WIDE = 6  # terms of one equation
STEEP = 8  # the greatest factor in one


@dataclass(frozen=True)
class Term:
    """A number of a state: the sum over these observations of their value, or of whether they have the value `of`. The sizes
    of `Written.sized` come after the observations."""
    seen: tuple[int, ...]
    of: Any = None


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
            found.append(Term(tuple(seen)))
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
    for i, xs in enumerate(columns):
        for j, ys in enumerate(columns):
            # An order that the bounds of both do not give already.
            if i != j and max(xs) > min(ys) and all(x <= y for x, y in zip(xs, ys, strict=True)):
                found.append((f"order {i} {j}", s.two("Le", said(w, ts[i]), said(w, ts[j]))))
    return found[:most]


def counts(rows: list[tuple[int, ...]], field: int, width: int) -> tuple[set[int], int] | None:
    """A field equal to a count of labels, or a constant minus such a count.

    One column is redundant since all counts sum to the size of the map. Use only labels present in these rows, so a
    conditional count does not guess which side a missing label belongs to.
    """
    seen = [i for i in range(width) if any(r[i] for r in rows)]
    if not seen or len({r[field] for r in rows}) < 2:
        return None
    size = sum(rows[0][:width])
    for *cs, a, k in hull([[*(r[i] for i in seen[:-1]), r[field]] for r in rows]):
        if a != 1 or not any(cs):
            continue
        group = {i for i, c in zip(seen[:-1], cs, strict=True) if c}
        if set(cs) <= {-1, 0} and k == 0:
            return group, 0
        if set(cs) <= {0, 1} and k > 0:
            return (set(seen) - group, 0) if k == size else (group, k)
    return None


def phases(w: Written, states: list[Any], most_terms: int, most: int) -> list[tuple[str, Node]]:
    """Try two mutually exclusive counts over a map of labels. A count is exact while positive. When both are zero,
    a label counted by one side implies the other phase. Learn the allowed labels of each phase from these witnesses.
    """
    s, fs = w.syntax, families(w)
    fields = [f.at[0] for f in fs if f.key is None and f.seen[0].type[0] in (INT, NAT, RANGE)]
    if len(fields) < 2:
        return []
    for f in fs:
        o = f.seen[0]
        if not f.key or o.type[0] != DATA or any(w.decls[o.type[1]]["args"]):
            continue
        vs = w.values(o.type) or []
        n, size = len(vs), len(f.at)
        if not vs or n - 1 + len(fields) > most_terms:
            continue
        looks = [w.look(v) for v in states]
        rows = list(dict.fromkeys((*(sum(x[i] == v for i in f.at) for v in vs), *(x[i] for i in fields))
                                  for x in looks))
        labels = set(range(n))
        columns = range(n, n + len(fields))
        active = {i: [r for r in rows if r[i] > 0] for i in columns if min(r[i] for r in rows) == 0}
        for a, b in combinations(active, 2):
            if not active[a] or not active[b] or any(r[b] for r in active[a]):
                continue

            def side(i: int) -> set[int]:
                rule = counts(active[i], i, n)
                return rule[0] if rule and not rule[1] else set()

            left, right = side(a), side(b)
            if not left or not right or left & right:
                continue

            # With both counters zero a row containing a counted label can only belong to the opposite phase.
            zero = [r for r in rows if not (r[a] or r[b])]

            def support(i: int, other: set[int]) -> set[int]:
                forced = [r for r in zero if any(r[k] for k in other)]
                return {j for r in active[i] + forced for j in labels if r[j]}

            u, v = support(a, right), support(b, left)
            if u | v != labels:
                continue
            if any(not any(all(not r[j] for j in absent) for absent in (labels - u | left, labels - v | right))
                   for r in zero):
                continue

            def count(group: set[int]) -> Node:
                val = w.seen(o, names(f, 0))
                chosen = s.set([w.value(vs[j], o.type, {}) for j in sorted(group)])
                return s.size(s.chosen("k", w.domain(f.key), s.two("In", val, chosen)))

            def scalar(i: int) -> Node:
                return w.seen(w.observations[fields[i - n]], {})

            def phase(i: int, j: int, group: set[int], allowed: set[int]) -> Node:
                parts = [s.two("Eq", scalar(j), s.integer(0)), s.two("Eq", scalar(i), count(group))]
                if labels - allowed:
                    parts.append(s.two("Eq", count(labels - allowed), s.integer(0)))
                return s.join("And", parts)

            out = []
            # Can a whole population wait in a group when its counter is zero?
            for i, group in ((a, left), (b, right)):
                if all(r[i] or sum(r[k] for k in group) < size for r in rows):
                    off = s.two("Eq", scalar(i), s.integer(0))
                    out.append((f"below {i}", s.two("Implies", off, s.two("Lt", count(group), s.integer(size)))))
                bounds = s.two("And", s.two("Ge", scalar(i), s.integer(0)), s.two("Le", scalar(i), s.integer(size)))
                out.append((f"range {i}", bounds))

            # Keep the unconditional count laws. A label can force a count to an extreme, and sometimes
            # also force every other entry to have one label. The latter gives the writer a singleton count.
            for i in columns:
                rule = counts(rows, i, n)
                if rule is None:
                    continue
                group, k = rule
                body = s.two("Eq", s.two("Add", scalar(i), count(group)), s.integer(k)) if k else s.two("Eq", scalar(i), count(group))
                out.append((f"count {i} {sorted(group)} {k}", body))
                if k:
                    continue
                for edge in (0, size):
                    triggers = {j for j in labels if all(r[i] == edge for r in rows if r[j])}
                    if not triggers:
                        continue
                    present = s.two("Gt", count(triggers), s.integer(0))
                    equal = s.two("Eq", scalar(i), s.integer(edge))
                    out.append((f"edge {i} {edge} {sorted(triggers)}", s.two("Implies", present, equal)))
                    for j in sorted(labels - triggers):
                        if all(r[j] == size - 1 for r in rows if any(r[t] for t in triggers)):
                            body = s.two("Eq", count({j}), s.integer(size - 1))
                            out.append((f"others {i} {edge} {j}", s.two("Implies", present, body)))
            # Keep the disjunction as one predicate when the writer takes conjunctions apart.
            neither = s.two("And", s.no(phase(a, b, left, u)), s.no(phase(b, a, right, v)))
            out.append((f"phases {f.at[0]} {a} {b}", s.no(neither)))
            return out if len(out) <= most else []
    return []


def windows(w: Written, graph: Node, states: list[Any], starts: int, room: int, greatest: int) -> list[tuple[str, Node]]:
    """A range whose midpoint is read and whose initial extent is a sequence. Look for the ordering of the
    sequence and for a pivot separating the parts which have been left behind."""
    s = w.syntax
    fields = {o.path[0][1]: i for i, o in enumerate(w.observations) if len(o.path) == 1 and o.path[0][0] == "field"
              and o.type[0] in (INT, NAT, RANGE)}
    for x, y in dict.fromkeys(midpoints(graph, w.owner)):
        if x not in fields or y not in fields:
            continue
        lo, hi = fields[x], fields[y]
        looks = [w.look(v) for v in states]
        base = looks[0][lo]
        if base not in (0, 1) or any(v[lo] != base for v in looks[:starts]):
            continue
        for j, o in enumerate(getattr(w, "sized", [])):
            if o.type[0] != SEQ or o.type[1][0] != INT or any(k == "at" for k, _, _ in o.path):
                continue
            rows = [(w.at(v, o)[1:], r) for v, r in zip(states, looks, strict=True)]
            if any(r[hi] != len(q) + base - 1 for q, r in rows[:starts]):
                continue
            if any(not (base <= r[lo] <= r[hi] + 1 <= len(q) + base and len(q) <= room) for q, r in rows):
                continue

            def scalar(i: int) -> Node:
                return w.seen(w.observations[i], {})

            def length(d: int) -> Node:
                size = s.size(w.seen(o, {}))
                return s.two("Add", size, s.integer(d)) if d else size

            def at(index: Node) -> Node:
                return s.index(w.seen(o, {}), s.two("Sub", index, s.integer(base)) if base else index)

            def each(body: Node, start: int = base) -> Node:
                in_range = s.two("Lt", s.name("i"), length(base))
                return s.all([s.binder("i", {"In": s.range(start, room + base - 1)})], s.two("Implies", in_range, body))

            # Give both the relative and the static bounds. The evaluator needs the latter when a
            # quantifier or sequence index uses a symbolic integer before the length is known.
            rules = [s.two("Ge", scalar(lo), s.integer(base)), s.two("Le", scalar(lo), length(base)),
                     s.two("Ge", scalar(hi), s.integer(base - 1)), s.two("Le", scalar(hi), length(base - 1)),
                     s.two("Le", scalar(lo), s.integer(room + base)), s.two("Le", scalar(hi), s.integer(room + base - 1)),
                     s.two("Le", scalar(lo), s.two("Add", scalar(hi), s.integer(1)))]
            if all(q for q, _ in rows):
                rules.append(s.two("Gt", length(0), s.integer(0)))
            if all(list(q) == sorted(q) for q, _ in rows):
                rules.append(each(s.two("Le", at(s.two("Sub", s.name("i"), s.integer(1))), at(s.name("i"))), base + 1))

            # Look for a pivot separating the discarded prefix and suffix.
            for pivot in fields.values():
                if pivot in (lo, hi) or not all(1 <= r[pivot] <= greatest for _, r in rows):
                    continue
                if not all(all((i >= r[lo] or v < r[pivot]) and (i <= r[hi] or v > r[pivot]) for i, v in enumerate(q, base)) for q, r in rows):
                    continue
                rules.extend([s.two("Ge", scalar(pivot), s.integer(1)), s.two("Le", scalar(pivot), s.integer(greatest))])
                for edge, op in ((lo, "Lt"), (hi, "Gt")):
                    rules.append(each(s.two("Implies", s.two(op, s.name("i"), scalar(edge)), s.two(op, at(s.name("i")), scalar(pivot)))))

                # A cursor can be one before the first index or point to an occurrence of that pivot.
                # Some control values require an empty interval or a populated cursor.
                for cursor in fields.values():
                    if cursor in (lo, hi, pivot) or not any(r[cursor] >= base for _, r in rows):
                        continue
                    if not all(r[cursor] == base - 1 or base <= r[cursor] < len(q) + base and q[r[cursor] - base] == r[pivot] for q, r in rows):
                        continue
                    rules.extend([s.two("Ge", scalar(cursor), s.integer(base - 1)), s.two("Le", scalar(cursor), length(base - 1)),
                                  s.two("Le", scalar(cursor), s.integer(room + base - 1)),
                                  s.two("Implies", s.two("Ge", scalar(cursor), s.integer(base)), s.two("Eq", at(scalar(cursor)), scalar(pivot)))])
                    for i, obs in enumerate(w.observations):
                        if obs.type[0] not in (BOOL, DATA) or len(obs.path) != 1 or obs.member is not None or w.numbered(obs.type):
                            continue
                        for value in w.values(obs.type) or []:
                            here = [r for _, r in rows if r[i] == value]
                            if here and all(r[lo] > r[hi] or r[cursor] >= base for r in here):
                                cond = w.holds(Literal(obs, frozenset([value])), {})
                                rules.append(s.two("Implies", cond, s.two("Or", s.two("Gt", scalar(lo), scalar(hi)),
                                                                           s.two("Ge", scalar(cursor), s.integer(base)))))
            return [(f"window {j} {lo} {hi} {i}", e) for i, e in enumerate(rules)]
    return []


__all__ = ["Seen", "Term", "hull", "laws", "number", "phases", "terms", "windows"]
