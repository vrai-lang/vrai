"""Exclusions that a sample suggests: two things that no known state shows together.

Ordinary exclusions have one or two literals. A relation between two keys can require both directions of
membership and a label at each end. Like a law, each exclusion is a guess for the writer to check.
"""
import itertools
import sys
from pathlib import Path
from typing import Any, Iterator

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from bounds import Family, families  # noqa: E402
from language import BOOL, DATA, FALSE, TRUE, Cube, Literal, Sample, Seen, Unsupported  # noqa: E402
from syntax import Node, Written  # noqa: E402


def literals(w: Written) -> list[Literal]:
    """Each value of each finite observation, without quantities."""
    found = []
    for o in w.observations:
        if o.type in w.indices or not w.numbered(o.type):
            found += [Literal(o, frozenset([v])) for v in w.values(o.type) or []]
    return found


def orbit(w: Written, cube: Cube) -> Any:
    """The same for every renaming of the cube."""
    return min(tuple(sorted((w.place[x.seen], repr(sorted(x.allowed, key=repr))) for x in xs)) for xs in w.instances(cube))


def exclusions(w: Written, sample: Sample, most_tried: int, most: int) -> list[Cube]:
    """Cubes without a known state whose parts have one, those about the fewest elements first."""
    if w.mute:
        return []
    known, seen, found = [], set(), []
    for x in literals(w):
        cube = Cube((x,))
        if sample.hit(cube) is not None:
            known.append(x)
        elif (key := orbit(w, cube)) not in seen:
            seen.add(key)
            found.append(cube)
    pairs = ((x, y) for x, y in itertools.combinations(known, 2) if x.seen != y.seen)
    for x, y in itertools.islice(pairs, most_tried):
        cube = Cube((x, y))
        if sample.hit(cube) is None and (key := orbit(w, cube)) not in seen:
            seen.add(key)
            found.append(cube)
    return sayable(w, found, most)


def given(w: Written, sample: Sample, x: Literal, most: int) -> list[Cube]:
    """What may exclude `x`, after a step came to it that no known state shows. The clause that nothing is like `x` says all of these
    together, so what is left of them is what still holds where `x` does."""
    seen, found = set(), []
    for y in literals(w):
        cube = Cube((x, y))
        if y.seen != x.seen and sample.hit(cube) is None and (key := orbit(w, cube)) not in seen:
            seen.add(key)
            found.append(cube)
    return sayable(w, found, most)


def sayable(w: Written, found: list[Cube], most: int) -> list[Cube]:
    """Those that have a clause which the writer can use, at most `most`, those about the fewest elements first."""
    kept = []
    for cube in sorted(found, key=lambda c: (len(w.elements(c)), len(c.literals), orbit(w, c))):
        try:
            w.clause(cube)
        except Unsupported:
            continue
        if w.symbolic(cube):
            kept.append(cube)
    return kept[:most]

def entries(f: Family) -> dict[Any, Seen]:
    """Align observations of different maps by key, independent of their iteration order."""
    return {x: o for o in f.seen for kind, x, _ in o.path if kind == "at"}


def guarded_labels(w: Written, sample: Sample, edge: Seen, labels: dict[Any, Seen]) -> tuple[set[Any], list[tuple[str, Node]]]:
    """Which labels force the constructor that carries the relation? Membership alone cannot
    distinguish an empty set in that constructor from another constructor with no such set."""
    s = w.syntax
    *base, (_, i, key), (_, tag, variant) = edge.path
    kinds: dict[Any, set[int]] = {}
    for v in sample.states:
        for x, label in labels.items():
            value = w.locate(v, (*base, ("at", x, key)))
            kinds.setdefault(w.at(v, label), set()).add(value["k"])

    rules = []
    names = {(key, i): "k"}
    field = w.place_(Seen(edge.path[:-1], None, None, variant), names)
    for k, args in enumerate(w.decls[variant[1]]["args"]):
        vs = frozenset(v for v, tags in kinds.items() if tags == {k})
        if not vs or len(args) != 1 or args[0][0]:
            continue
        when = w.holds(Literal(labels[i], vs), names)
        test = s.unary(field, w.constructor(variant, k), w.items, s.boolean(True), s.boolean(False))
        rules.append((f"tag {k}", s.all([s.binder("k", w.domain(key))], s.two("Implies", when, test))))
    return {v for v, tags in kinds.items() if tags == {tag}}, rules


def relations(w: Written, most: int) -> Iterator[Seen]:
    """One representative i -> j for each map from keys to sets of keys. Sample.hit renames both."""
    for o in w.observations:
        if not o.path or o.member is None or o.of not in w.indices or o.path in w.sequence_paths:
            continue
        path = o.path[:-1] if o.path[-1][0] == "payload" else o.path
        if not path or path[-1][0] != "at" or any(k == "at" for k, _, _ in path[:-1]):
            continue
        _, i, key = path[-1]
        keys = w.values(key) or []
        if key == o.of and 2 <= len(keys) <= most and [i, o.member] == keys[:2]:
            yield o


def links(w: Written, sample: Sample, most: int) -> list[tuple[str, Node]]:
    """Group labels that force a common flag. If every pair in the group is linked in at least
    one direction, the labels with no outgoing links cannot coexist at different keys."""
    if w.mute:
        return []
    for edge in relations(w, most):
        fields = [f for f in families(w) if f.key == edge.of]
        present = Literal(edge, frozenset([TRUE]))
        i, j = w.elements(Cube((present,)))
        absent = Literal(edge, frozenset([FALSE]))
        reverse = w.renamed(absent, {i: j, j: i})
        flags = [entries(f)[i[1]] for f in fields if f.seen[0].type[0] == BOOL]
        if not flags:
            continue
        for f in fields:
            t = f.seen[0].type
            if t[0] != DATA or t in w.indices or any(w.decls[t[1]]["args"]):
                continue
            labels = entries(f)
            left, right = labels[i[1]], labels[j[1]]
            if edge.path[-1][0] == "payload":
                values, rules = guarded_labels(w, sample, edge, labels)
            else:
                values = {v for at in f.at for v in sample.masks[at]}
                rules = []

            def excludes(v: Any, literal: Literal) -> bool:
                return sample.hit(Cube((Literal(left, frozenset([v])), literal))) is None

            empty = {v for v in values if excludes(v, present)}
            for flag, sign in itertools.product(flags, (TRUE, FALSE)):
                opposite = Literal(flag, frozenset([sign]))
                group = frozenset(v for v in values if excludes(v, opposite))
                if not group & empty or not group - empty:
                    continue
                both = (Literal(left, group), Literal(right, group))
                disconnected = Cube((*both, absent, reverse))
                if sample.hit(Cube(both)) is None or sample.hit(disconnected) is not None:
                    continue
                return [*rules, ("flag", w.tree(Cube((both[0], opposite)))),
                        ("empty", w.tree(Cube((Literal(left, group & empty), present)))),
                        ("linked", w.tree(disconnected))]
    return []
