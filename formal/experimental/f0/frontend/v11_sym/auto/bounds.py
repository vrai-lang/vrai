"""Bounds for the integers of a state, from the numbers of its source.

An `Int` is a checked 64-bit integer, so a step from a state that no run reaches can overflow, and a proof needs a bound. The rule:

Take the integers of the state whose type gives no bound: each field, each entry of a map for all of its keys, and the sums of two
or three fields. Take the numbers of the source: those that `init`, `next` and the invariants reach, the sizes of the finite types
that are keys, the values at the starts, and the neighbours of all these, because a guard may be strict. For each integer, alone and
while a listed control field has a certain value, offer the number that is the closest on each side and that no state of the sample
contradicts. If a step loses a bound, the next number is offered. After a few of them comes one number that is far from all of
these and as far from the end of an `Int`, and then none. The real bound may be a product that the source never writes down, and it
can follow from another clause. All that the proof then needs of this number is that no sum overflows.

Nothing is assumed. A bound that is offered is an invariant like any other, and the kernel has to find that it holds at the starts
and that each step keeps it. A step that overflows from a state within the bounds is still a failure of the proof.
"""
from bisect import bisect_left, bisect_right
from dataclasses import dataclass
from itertools import combinations
from typing import Any

from language import BOOL, DATA, INT, MAP, NAT, OPT, Literal, Seen
from syntax import Node, Written


@dataclass(frozen=True)
class Bound:
    """A candidate, and those that take its place in turn if a step loses it."""
    label: str
    tree: Node
    looser: tuple["Bound", ...] = ()


@dataclass(frozen=True)
class Family:
    """One observation, or the same one at every key of a map."""
    seen: tuple[Seen, ...]
    at: tuple[int, ...]  # their places among the observations
    key: Any  # the type of the key, or none


def families(w: Written) -> list[Family]:
    found: dict[Any, list[int]] = {}
    for i, o in enumerate(w.observations):
        if o.member is None and sum(kind == "at" for kind, _, _ in o.path) <= 1:
            found.setdefault((tuple((kind, None if kind == "at" else x) for kind, x, _ in o.path), o.type), []).append(i)
    out = []
    for at in found.values():
        seen = tuple(w.observations[i] for i in at)
        key = next((u for kind, _, u in seen[0].path if kind == "at"), None)
        if key is None or key in w.indices and len(at) == len(w.values(key) or []):
            out.append(Family(seen, tuple(at), key))
    return out


def names(f: Family, i: int) -> dict[Any, str]:
    return {(u, x): "k" for kind, x, u in f.seen[i].path if kind == "at"}


def bounds(w: Written, looks: list[tuple[Any, ...]], starts: int, numbers: list[int], few: int, terms: int, chain: int,
           most: int, far: int) -> list[Bound]:
    """The first `starts` of `looks` are those of the starts."""
    s, every = w.syntax, families(w)
    whole = [f for f in every if f.seen[0].type[0] in (INT, NAT)][:terms]
    control = [f for f in every if f.seen[0].type[0] in (DATA, BOOL, OPT) and len(w.values(f.seen[0].type) or []) in range(2, few + 1)]
    known = set(numbers) | {len(w.values(t) or []) for t in w.indices}
    known |= {look[i] for look in looks[:starts] for f in whole for i in f.at}

    def offer(label: str, term: Any, xs: list[int], more: set[int], wrap: Any, tight: tuple[int | None, int | None],
              widest: tuple[int, ...] = ()) -> tuple[list[Bound], tuple[int | None, int | None], tuple[int | None, int | None]]:
        """Bounds of these values, if they say more than `tight`, and the closest and the loosest of both sides."""
        line = sorted({n + d for n in known | more for d in (-1, 0, 1)})
        up, down = line[bisect_left(line, max(xs)):][:chain], line[:bisect_right(line, min(xs))][::-1][:chain]
        out, ends, last = [], [], []
        for op, side, ns, old in (("Ge", "lower", down, tight[0]), ("Le", "upper", up, tight[1])):
            sign = 1 if op == "Ge" else -1
            ns = [n for n in [*ns, *(-sign * n for n in widest)] if old is None or sign * n > sign * old]
            ends.append(ns[0] if ns else old)
            last.append(ns[-1] if ns else old)
            row = [Bound(f"{side} {label} {n}", wrap(s.two(op, term(), s.integer(n)))) for n in ns]
            if row:
                out.append(Bound(row[0].label, row[0].tree, tuple(row[1:])))
        return out, (ends[0], ends[1]), (last[0], last[1])

    single: list[Bound] = []
    while_: list[Bound] = []
    ends: dict[int, tuple[int | None, int | None]] = {}
    last: dict[int, tuple[int | None, int | None]] = {}  # the loosest that may take their place
    bags: set[Seen] = set()
    for a, f in enumerate(whole):
        close = (lambda body, f=f: s.all([s.binder("k", w.domain(f.key))], body)) if f.key else (lambda body: body)
        # Counting a missing key as zero hides the distinction between an
        # absent key and a stored zero. A removal can depend on that distinction.
        o = f.seen[0]
        if o.path and o.path[-1][0] == "count":
            bag = Seen(o.path[:-1], None, None, (MAP, o.path[-1][2], (INT,)))
            if bag not in bags and any(look[i] > 0 for look in looks for i in f.at):
                bags.add(bag)
                field = w.place_(bag, names(f, 0))
                keys = s.expr({"Method": {"receiver": field, "method": s.ident("keys"), "args": []}})
                positive = s.two("Gt", s.index(field, s.name(w.items)), s.integer(0))
                body = s.all([s.binder(w.items, {"In": keys})], positive)
                single.append(Bound(f"positive {a}", close(body)))
        term = lambda f=f: w.seen(f.seen[0], names(f, 0))
        least = 0 if f.seen[0].type[0] == NAT else None
        made, ends[a], last[a] = offer(str(a), term, [look[i] for look in looks for i in f.at], set(), close, (least, None), (far,))
        single += made
        for b, c in enumerate(control):
            if c.key not in (None, f.key):
                continue
            for v in w.values(c.seen[0].type) or []:
                if any(True for _ in w.inside(v, c.seen[0].type)):
                    continue  # it speaks of a key
                xs = [look[i] for look in looks for n, i in enumerate(f.at) if look[c.at[n if c.key else 0]] == v]
                if not xs:
                    continue
                here = lambda c=c, v=v: w.holds(Literal(c.seen[0], frozenset({v})), names(c, 0))
                wrap = lambda body, here=here, close=close: close(s.two("Implies", here(), body))
                kind = (w.values(c.seen[0].type) or []).index(v)
                while_ += offer(f"{a} while {b} {kind}", term, xs, set(), wrap, last[a])[0]
    sums: list[Bound] = []
    plain = [a for a, f in enumerate(whole) if f.key is None]
    for n in (2, 3):
        for some in combinations(plain, n):
            at = [whole[a].at[0] for a in some]
            xs = [sum(look[i] for i in at) for look in looks]
            parts = [ends[a] for a in some]
            tight = tuple(None if any(p[i] is None for p in parts) else sum(p[i] for p in parts) for i in (0, 1))
            term = lambda some=some: s.join("Add", [w.seen(whole[a].seen[0], {}) for a in some])
            sums += offer("+".join(map(str, some)), term, xs, set(xs[:starts]), lambda body: body, tight)[0]
    # The parts of a sum mostly give its lower bound, so those from above come first.
    sums.sort(key=lambda b: not b.label.startswith("upper"))
    half = max(0, most - len(single)) // 2
    return [*single, *while_[:max(half, most - len(single) - len(sums))], *sums][:most]
