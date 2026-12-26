"""Exclusions suggested by a sample, up to renaming the elements of index types.

A pair may need a Boolean guard. Every exclusion remains a guess until the writer proves it on all starts and steps.
"""
import itertools
import sys
from collections.abc import Iterator
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from language import BOOL, Cube, Literal, Sample, Unsupported  # noqa: E402
from syntax import Written  # noqa: E402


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


def guarded(known: list[Literal]) -> Iterator[tuple[Literal, ...]]:
    """A pair of fields under a Boolean guard on the same record. Visit each choice of fields once."""
    records: dict[tuple[Any, ...], dict[str, list[Literal]]] = {}
    for x in known:
        path = x.seen.path
        if path and path[-1][0] == "field":
            records.setdefault(path[:-1], {}).setdefault(path[-1][1], []).append(x)
    for fields in records.values():
        guards = {name for name, xs in fields.items() if xs[0].seen.type == (BOOL,) and xs[0].seen.member is None}
        if guards:
            for a, b, c in itertools.combinations(fields, 3):
                if a in guards or b in guards or c in guards:
                    yield from itertools.product(fields[a], fields[b], fields[c])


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
    # Spend only the trials left after pairs on guarded pairs. At that point every pair has been
    # tested, so a missing pair tells us that one of the three literals would be redundant.
    missing: set[frozenset[Literal]] = set()
    extra = []
    for terms in itertools.islice(itertools.chain(pairs, guarded(known)), most_tried):
        if len(terms) == 3 and any(frozenset(pair) in missing for pair in itertools.combinations(terms, 2)):
            continue
        cube = Cube(terms)
        if sample.hit(cube) is not None:
            continue
        if len(terms) == 2:
            missing.add(frozenset(terms))
        if (key := orbit(w, cube)) not in seen:
            seen.add(key)
            (found if len(terms) == 2 else extra).append(cube)
    kept = sayable(w, found, most)
    if len(kept) < most:
        kept.extend(sayable(w, extra, most - len(kept)))
    return kept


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
