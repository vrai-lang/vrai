"""Exclusions that a sample suggests: two things that no known state shows together.

Each is the clause of a cube with one or two literals, up to renaming the elements of index types, so it says something of every
element or of every two. Like a law it is a guess. The writer has to find it kept by every step from an arbitrary state.
"""
import itertools
import sys
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from language import Cube, Literal, Sample, Unsupported  # noqa: E402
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
