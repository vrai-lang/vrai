"""Linear and conditional laws that every state of a sample satisfies, as candidates.

The numbers of a state are its integers, the sizes of its sets and sequences, its Booleans, and for a map from an index the sum of its integers
or how many of its entries have a value. Linear laws use the affine hull or an order of two numbers. See bounds.py for the
ordinary bound search. Sequence comparisons use the range of the compared field in the sampled starts. The writer still
has to establish every law initially and preserve it on every step.
"""
import sys
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import lcm
from pathlib import Path
from typing import Any, Iterable

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from bounds import families, names  # noqa: E402
from guards import intervals  # noqa: E402
from language import BOOL, DATA, INT, NAT, RANGE, SEQ, SET, TRUE, Literal, Seen, Unsupported, frozen  # noqa: E402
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


def queue_sets(w: Written, looks: list[tuple[Any, ...]], j: int, members: dict[Any, int],
               terms: int) -> Iterable[tuple[str, Node]]:
    """Relate queue membership to nonempty sets at the same key, without quantifying their elements."""
    s = w.syntax
    x, at = next(iter(members.items()))
    queue = w.observations[at]
    key = queue.of
    if key is None:
        return
    columns: dict[Any, dict[Any, list[int]]] = {}
    for i, o in enumerate(w.observations):
        if o.member is None or o.path in w.entries or o.path in w.sequence_paths:
            continue
        keys = [v for k, v, _ in o.path if k == "at"]
        if len(keys) != 1 or o.path[-1] != ("at", keys[0], key):
            continue
        columns.setdefault(o.path[:-1], {}).setdefault(keys[0], []).append(i)
    sets = [f for f in columns.values() if f.keys() == members.keys()][:terms]
    if not sets:
        return
    # Each row describes one key in one sampled state. Keep only distinct patterns.
    rows = {(r[m] == TRUE, *(any(r[i] == TRUE for i in f[v]) for f in sets))
            for v, m in members.items() for r in looks}
    waiting = {r for r in rows if r[0]}
    if not waiting or waiting == rows:
        return
    queued = w.seen(queue, {(key, x): "k"})
    occupied = [{r for r in rows if r[i + 1]} for i in range(len(sets))]

    def nonempty(i: int) -> Node:
        field = w.place_(w.observations[sets[i][x][0]], {(key, x): "k"})
        return s.no(s.expr({"Method": {"receiver": field, "method": s.ident("is_empty"), "args": []}}))

    def implies(a: Node, b: Node) -> Node:
        return s.all([s.binder("k", w.domain(key))], s.two("Implies", a, b))

    for i, active in enumerate(occupied):
        if waiting <= active < rows:
            yield f"queued {j} {i}", implies(queued, nonempty(i))
        if active and active <= waiting:
            yield f"pending {j} {i}", implies(nonempty(i), queued)
    for a, b in combinations(range(len(sets)), 2):
        both = occupied[a] & occupied[b]
        if both and both <= waiting and occupied[a] - waiting and occupied[b] - waiting:
            yield f"pending {j} {a} {b}", implies(s.two("And", nonempty(a), nonempty(b)), queued)


def queue_laws(w: Written, looks: list[tuple[Any, ...]], groups: list[Any], terms: int) -> Iterable[tuple[str, Node]]:
    """Relate queue membership to set contents or numeric values at the same keys."""
    s = w.syntax
    for j, seq in enumerate(getattr(w, "sized", [])[:terms]):
        if seq.path not in w.sequence_paths or any(k == "at" for k, _, _ in seq.path):
            continue
        key = w.typed(seq.type[1])
        members = {o.member: i for i, o in enumerate(w.observations) if o.path == seq.path and o.member is not None}
        if not members or key not in w.indices:
            continue
        try:
            domains = [(w.domain(key), set(members))]
        except Unsupported:
            continue
        yield from queue_sets(w, looks, j, members, terms)
        for name, of, vs in groups[:terms]:
            if w.typed(of) != key:
                continue
            try:
                domains.append(({"In": s.name(w.path(name))}, {frozen(v) for v in vs}))
            except Unsupported:
                continue
        for k, f in enumerate(families(w)[:terms]):
            if f.key != key or f.seen[0].type[0] not in (INT, NAT, RANGE):
                continue
            entries = {next(x for kind, x, _ in o.path if kind == "at"): i for o, i in zip(f.seen, f.at, strict=True)}
            if entries.keys() != members.keys():
                continue
            queued = {x: {r[i] for r in looks if r[members[x]] == TRUE} for x, i in entries.items()}
            absent = {x: {r[i] for r in looks if r[members[x]] != TRUE} for x, i in entries.items()}
            for g, (domain, keys) in enumerate(domains):
                if not keys or not all(len(queued.get(x, ())) == 1 for x in keys):
                    continue
                values = set().union(*(queued[x] for x in keys))
                if len(values) != 1:
                    continue
                value = values.pop()
                iff = all(value not in absent[x] for x in keys)
                x, i = next(iter(members.items()))
                member = w.seen(w.observations[i], {(key, x): "k"})
                matches = s.two("Eq", w.seen(f.seen[0], names(f, 0)), s.integer(value))
                body = s.two("Eq" if iff else "Implies", member, matches)
                yield f"queue {j} {k} {g}", s.all([s.binder("k", domain)], body)
                if g == 0:
                    break


def sequence_laws(w: Written, states: list[Any], looks: list[tuple[Any, ...]], terms: int, room: int) -> Iterable[tuple[str, Node]]:
    """Suggest relations between a sequence and the scalar fields of the same state."""
    s = w.syntax
    fields = [(i, o) for i, o in enumerate(w.observations) if o.member is None and all(k != "at" for k, _, _ in o.path)]
    flags = [(i, o) for i, o in fields if o.type[0] == BOOL][:terms]
    counts = [(i, o) for i, o in fields if o.type[0] in (INT, NAT, RANGE)][:terms]
    for j, seq in enumerate(getattr(w, "sized", [])[:terms]):
        if seq.type[0] != SEQ or any(k == "at" for k, _, _ in seq.path):
            continue
        size = len(w.observations) + j
        widths = {row[size] for row in looks}
        if len(widths) > 1:
            # A counter can agree with the length only while a flag is set (or clear).
            for i, flag in flags:
                for value in w.values(flag.type) or []:
                    here = [r for r in looks if r[i] == value]
                    if len({r[size] for r in here}) < 2:
                        continue
                    for k, count in counts:
                        if all(r[size] == r[k] for r in here) and any(r[size] != r[k] for r in looks):
                            guard = w.holds(Literal(flag, frozenset([value])), {})
                            eq = s.two("Eq", w.seen(count, {}), s.size(w.seen(seq, {})))
                            yield f"length {j} {k} while {i} {value == TRUE}", s.two("Implies", guard, eq)
            continue

        # For a fixed buffer, look for a uniform fill value beyond a moving endpoint.
        # Use only Booleans and nullary constructors, never a sampled opaque identity.
        if not widths:
            continue
        width = next(iter(widths))
        if not 0 < width <= room:
            continue
        elem = w.typed(seq.type[1])
        if elem[0] != BOOL and not (elem[0] == DATA and w.decls[elem[1]]["kind"] == "variant"):
            continue
        rows = [w.at(v, seq)[1:] for v in states]
        for i, start in counts:
            if start.type[0] != RANGE or start.type[2] + width - 1 >= 2**63:
                continue
            for k, end in counts:
                if i == k:
                    continue
                used = [max(0, r[k] - r[i]) for r in looks]
                if 0 not in used or max(used) < width:
                    continue
                fill = rows[used.index(0)][0]
                if elem[0] == DATA and len(fill) != 2:
                    continue
                if not any(x != fill for row in rows for x in row):
                    continue
                if any(x != fill for row, n in zip(rows, used, strict=True) for x in row[n:]):
                    continue
                try:
                    default = w.value(fill, elem, {})
                except Unsupported:  # A constructor from an indirect import may have no name here.
                    continue
                pos = s.two("Add", w.seen(start, {}), s.name("i"))
                inactive = s.two("Ge", pos, w.seen(end, {}))
                padded = s.two("Eq", s.index(w.seen(seq, {}), s.name("i")), default)
                all_slots = s.all([s.binder("i", {"In": s.range(0, width - 1)})], s.two("Implies", inactive, padded))
                fixed = s.two("Eq", s.size(w.seen(seq, {})), s.integer(width))
                yield f"padding {j} {i} {k}", s.two("And", fixed, all_slots)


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


def comparison(pairs: Iterable[tuple[int, int]]) -> str | None:
    """Strongest order shared by all pairs. An unobserved region says nothing."""
    signs = {(x > y) - (x < y) for x, y in pairs}
    if not signs:
        return None
    if len(signs) == 1:
        return "Eq" if 0 in signs else "Lt" if -1 in signs else "Gt"
    if -1 not in signs or 1 not in signs:
        return "Le" if -1 in signs else "Ge"
    return None


def saved_positions(rows: list[tuple[Any, tuple[Any, ...]]], fields: list[int], starts: int, base: int) -> dict[int, set[int]]:
    """A position has one initial value below the base. Every other observed value must index its row's sequence."""
    positions = {}
    for i in fields:
        absent = rows[0][1][i]
        if absent >= base or any(r[i] != absent for _, r in rows[:starts]):
            continue
        present = {n for n, (_, r) in enumerate(rows) if r[i] != absent}
        if present and all(base <= rows[n][1][i] < len(rows[n][0]) + base for n in present):
            positions[i] = present
    return positions


def alternatives(w: Written, looks: list[tuple[Any, ...]], facts: list[tuple[Node, set[int]]]) -> list[Node]:
    """For each control value, look for a pair of facts that cover its rows but neither suffices alone."""
    s, out = w.syntax, []
    for i, obs in enumerate(w.observations):
        if obs.type[0] not in (BOOL, DATA) or len(obs.path) != 1 or obs.member is not None or w.numbered(obs.type):
            continue
        for value in w.values(obs.type) or []:
            here = {j for j, r in enumerate(looks) if r[i] == value}
            for (a, xs), (b, ys) in combinations(facts, 2):
                if here <= xs or here <= ys:
                    continue
                covered = xs | ys
                if here <= covered and len(covered) < len(looks):
                    cond = w.holds(Literal(obs, frozenset([value])), {})
                    out.append(s.two("Implies", cond, s.two("Or", a, b)))
    return out


def windows(w: Written, graph: Node, states: list[Any], starts: int, room: int, terms: int) -> list[tuple[str, Node]]:
    """Bound a shrinking interval and compare sequence elements to fields on observed regions."""
    s = w.syntax
    fields = {o.path[0][1]: i for i, o in enumerate(w.observations) if len(o.path) == 1 and o.path[0][0] == "field"
              and o.type[0] in (INT, NAT, RANGE)}
    sequences = [(j, o) for j, o in enumerate(getattr(w, "sized", []))
                 if o.type[0] == SEQ and o.type[1][0] == INT and all(k != "at" for k, _, _ in o.path)]
    if not sequences or len(fields) < 2 or not starts:
        return []
    pairs = dict.fromkeys(p for p in intervals(graph, w.owner) if p[0] in fields and p[1] in fields)
    looks = [w.look(v) for v in states] if pairs else []
    for x, y, middle in sorted(pairs, key=lambda p: not p[2]):
        lo, hi = fields[x], fields[y]
        base = looks[0][lo]
        if base not in (0, 1) or any(v[lo] != base for v in looks[:starts]):
            continue
        for j, o in sequences:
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

            def each(body: Node, start: int) -> Node:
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

            other = [i for i in fields.values() if i not in (lo, hi)][:terms]
            positions = saved_positions(rows, other, starts, base)

            # A prefix, suffix or single location can constrain a field independently
            # of the other regions. Require both endpoints of its range to occur at init.
            regions, points = [], []
            for i in other:
                initial = [r[i] for r in looks[:starts]]
                low, high = min(initial), max(initial)
                if low == high or any(not low <= r[i] <= high for r in looks):
                    continue
                before = comparison((v, r[i]) for q, r in rows for v in q[:r[lo] - base])
                after = comparison((v, r[i]) for q, r in rows for v in q[r[hi] + 1 - base:])
                found = []
                for k in positions:
                    op = comparison((q[r[k] - base], r[i]) for q, r in rows if r[k] >= base)
                    if op:
                        valid = s.two("Ge", scalar(k), s.integer(base))
                        found.append(s.two("Implies", valid, s.two(op, at(scalar(k)), scalar(i))))
                if not (before or after or found):
                    continue
                regions.extend([s.two("Ge", scalar(i), s.integer(low)), s.two("Le", scalar(i), s.integer(high))])
                for edge, side, op in ((lo, "Lt", before), (hi, "Gt", after)):
                    if op:
                        within = s.two(side, s.name("i"), scalar(edge))
                        regions.append(each(s.two("Implies", within, s.two(op, at(s.name("i")), scalar(i))), base))
                points.extend(found)

            if not middle and not regions:
                continue
            rules.extend(regions)
            for i in positions:
                rules.extend([s.two("Ge", scalar(i), s.integer(looks[0][i])), s.two("Le", scalar(i), length(base - 1)),
                              s.two("Le", scalar(i), s.integer(room + base - 1))])
            rules.extend(points)
            if positions:
                empty = {n for n, r in enumerate(looks) if r[lo] > r[hi]}
                facts = [(s.two("Gt", scalar(lo), scalar(hi)), empty)]
                facts.extend((s.two("Ge", scalar(i), s.integer(base)), present) for i, present in positions.items())
                rules.extend(alternatives(w, looks, facts))
            return [(f"window {j} {lo} {hi} {i}", e) for i, e in enumerate(rules)]
    return []


__all__ = ["Seen", "Term", "hull", "laws", "number", "phases", "terms", "windows"]
