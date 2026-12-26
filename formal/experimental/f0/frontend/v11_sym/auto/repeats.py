"""Sequences in which nothing is twice, as candidates.

A queue mostly has each waiting element once, because a guard refuses one that waits already. A proof needs that, since it is the
only bound of the length. The rule: for each sequence of the state, if no state of the sample has an element twice and some state
has two elements, offer that each value is at most once in it. It is said by how many places hold the value, which is how the checker
counts. An element is a tuple of parts, or one part, and each part is a range or a kind without arguments.

That the sample satisfies it proves nothing. It is an invariant like any other.
"""
from typing import Any

from language import DATA, RANGE, SEQ, Seen, Type, Unsupported
from syntax import Node, Written

TUPLE = 13


def parts(w: Written, t: Type) -> list[Type] | None:
    """The types of the variables that say an element, or none if it has a part that no variable can stand for."""
    found = [w.typed(u) for u in t[1]] if t[0] == TUPLE else [t]
    plain = lambda u: u[0] == RANGE or u in w.indices or u[0] == DATA and w.decls[u[1]]["kind"] == "variant" \
        and not any(w.decls[u[1]]["args"])
    return found if found and all(plain(u) and w.values(u) for u in found) else None


def once(w: Written, o: Seen, of: Type, vs: list[Type]) -> Node:
    s = w.syntax
    names = [f"x{i}" for i in range(len(vs))]
    each = [s.name(n) for n in names]
    whole = s.expr({"Tuple": each}) if of[0] == TUPLE else each[0]
    places = {"In": s.expr({"Range": {"lo": s.integer(0), "hi": s.size(w.seen(o, {})), "inclusive": False}})}
    held = s.chosen("i", places, s.two("Eq", s.index(w.seen(o, {}), s.name("i")), whole))
    return s.all([s.binder(n, w.domain(v)) for n, v in zip(names, vs, strict=True)], s.two("Le", s.size(held), s.integer(1)))


def repeats(w: Written, states: list[Any], most: int) -> list[tuple[str, Node, int]]:
    """Candidates with the size of their element domain. Leave larger domains alone."""
    found = []
    for i, o in enumerate(getattr(w, "sized", [])):
        if o.type[0] != SEQ or any(kind == "at" for kind, _, _ in o.path):
            continue
        of = w.typed(o.type[1])
        vs = parts(w, of)
        values = w.values(of) if vs else None
        if not vs or not values or len(values) > most:
            continue
        held = [w.at(v, o)[1:] for v in states]
        if any(len(x) > 1 for x in held) and all(len(set(x)) == len(x) for x in held):
            try:
                rule = once(w, o, of, vs)
            except Unsupported:
                continue  # The element type cannot be named from this unit.
            found.append((f"once {i}", rule, len(values)))
    return found
