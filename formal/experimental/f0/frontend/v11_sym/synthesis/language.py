"""The language of the clauses: what a state shows, cubes over it, and their text in Spock.

An observation is one thing to see in a state: a field, an entry of a map, or whether a set has an element. A cube says of
some observations which values they have, and a clause is the negation of a cube. A finite observation allows a set
of values, an unbounded integer an interval.

A cube may be about variables in the place of the elements of index types: opaque atoms, and ranges that are keys of a map.
Its instances give different elements to different variables, and with `ordered` integers in the order of the original.
Nothing here is specific to a model: the types and the names come from `probe types`.
"""
import itertools
import math
from dataclasses import dataclass
from functools import cached_property
from typing import Any

Value = Any  # as `V.toJson` writes it: a Boolean, an integer, a list, or {"k": tag, "a": arguments}
Type = tuple[Any, ...]
BOOL, INT, NAT, RANGE, DATA, OPT, TUPLE, SET, SEQ, MAP = 1, 2, 3, 4, 10, 11, 13, 14, 15, 16
CAP = 64  # values of a finite observation
RENAMINGS = 5000  # of the elements of index types


def frozen(v: Value) -> Any:
    """A value as a key. A Boolean is not the integer that Python takes it for."""
    if isinstance(v, bool):
        return ("b", v)
    if isinstance(v, int):
        return v
    if isinstance(v, dict):
        return ("c", v["k"], *map(frozen, v["a"]))
    return ("l", *map(frozen, v))


TRUE, FALSE = ("b", True), ("b", False)


class Unsupported(Exception):
    """The language has no words for this."""


@dataclass(frozen=True)
class Var:
    """A variable for an element of an index type."""
    index: int
    type: Type


@dataclass(frozen=True)
class Seen:
    """An observation: the fields and keys on the way to it, and the element if it is about a set."""
    path: tuple[tuple[str, Any, Type | None], ...]  # field, tuple part, map key ("at"), set payload or bag count
    member: Any
    of: Type | None  # the type of the element
    type: Type


@dataclass(frozen=True)
class Literal:
    seen: Seen
    allowed: frozenset[Any] | tuple[int | None, int | None]


@dataclass(frozen=True)
class Cube:
    literals: tuple[Literal, ...]
    ordered: bool = False


class Language:
    def __init__(self, types: dict[str, Any], sample: Value) -> None:
        self.decls = types["decls"]
        self.state: Type = tuple(types["state"])
        self.invariants: list[str] = types["invariants"]
        self.indices: set[Type] = {(DATA, i) for i, d in enumerate(self.decls) if d["kind"] == "atoms"}
        self.keys(self.state)
        self.few()
        self.observations: list[Seen] = []
        self.skipped: list[str] = []
        self.walk(self.state, sample, ())
        self.place = {o: i for i, o in enumerate(self.observations)}

    @staticmethod
    def typed(t: Any) -> Type:
        return tuple(Language.typed(x) if isinstance(x, list) else x for x in t)

    def fields(self, d: int) -> list[tuple[str, Type]]:
        return [(x, self.typed(t)) for x, t in self.decls[d]["args"][0]]

    def keys(self, t: Type) -> None:
        """Ranges that are keys of a map in the state."""
        if t[0] == MAP:
            key = self.typed(t[1])
            if key[0] == RANGE:
                self.indices.add(key)
            self.keys(self.typed(t[2]))
        elif t[0] == DATA and self.decls[t[1]]["kind"] == "struct":
            for _, u in self.fields(t[1]):
                self.keys(u)

    def few(self) -> None:
        """Keep the renamings few. An integer that is not renamed keeps its number, but an atom has no name without a variable."""
        size = lambda: math.prod(math.factorial(len(self.values(t) or [])) for t in self.indices)
        while size() > RENAMINGS:
            ranges = [t for t in self.indices if t[0] == RANGE]
            if not ranges:
                raise Unsupported(f"more than {RENAMINGS} renamings of the atoms")
            self.indices.remove(max(ranges, key=lambda t: t[2] - t[1]))

    def values(self, t: Type) -> list[Any] | None:
        """Every value, if there are few."""
        rows: list[list[Any]] = []
        match t[0]:
            case 1:
                return [FALSE, TRUE]
            case 4:
                return list(range(t[1], t[2] + 1)) if t[2] - t[1] < CAP else None
            case 10:
                for tag, args in enumerate(self.decls[t[1]]["args"]):
                    parts = [self.values(self.typed(u)) for _, u in args]
                    if any(p is None for p in parts):
                        return None
                    rows.append([("c", tag, *x) for x in itertools.product(*parts)])
            case 11:
                inner = self.values(self.typed(t[1]))
                if inner is None:
                    return None
                rows = [[("c", 0)], [("c", 1, x) for x in inner]]
            case 13:
                parts = [self.values(self.typed(u)) for u in t[1]]
                if any(p is None for p in parts):
                    return None
                rows = [[("c", 0, *x) for x in itertools.product(*parts)]]
            case _:
                return None
        found = [x for row in rows for x in row]
        return found if len(found) <= CAP else None

    def walk(self, t: Type, v: Value, path: tuple[Any, ...]) -> None:
        """The observations of a state of this type. The keys of a map are those that the sample has."""
        if t[0] == DATA and self.decls[t[1]]["kind"] == "struct":
            for (name, u), w in zip(self.fields(t[1]), v["a"], strict=True):
                self.walk(u, w, (*path, ("field", name, None)))
        elif t[0] == TUPLE and t[1]:
            for i, (u, w) in enumerate(zip(t[1], v["a"], strict=True)):
                self.walk(self.typed(u), w, (*path, ("part", i, None)))
        elif t[0] == MAP:
            for entry in v:
                key, w = entry["a"]
                self.walk(self.typed(t[2]), w, (*path, ("at", frozen(key), self.typed(t[1]))))
        elif t[0] == SET and self.values(self.typed(t[1])) is not None:
            for e in self.values(self.typed(t[1])):
                self.offer(Seen(path, e, self.typed(t[1]), (BOOL,)))
        elif t[0] in (INT, NAT) or self.values(t) is not None:
            self.offer(Seen(path, None, None, t))
        else:
            self.skipped.append(".".join(str(p[1]) for p in path))

    def offer(self, seen: Seen) -> None:
        try:
            self.text(seen, {})
            for x in self.values(seen.type) or []:
                self.constant(x, seen.type, {})
        except Unsupported as e:
            self.skipped.append(str(e))
        else:
            self.observations.append(seen)

    def look(self, v: Value) -> tuple[Any, ...]:
        """What a state shows, in the order of the observations."""
        return tuple(self.at(v, o) for o in self.observations)

    def at(self, v: Value, o: Seen) -> Any:
        t = self.state
        for kind, x, _ in o.path:
            if kind == "at":
                v = next((e["a"][1] for e in v if frozen(e["a"][0]) == x), None)
                if v is None:
                    raise Unsupported("a map key observed at the start is missing")
                t = self.typed(t[2])
            elif kind == "payload_keys":
                return frozen([e["a"][0] for e in v if e["a"][0]["k"] not in x])
            elif kind == "count":
                # A missing constructor contributes zero. No lookup of a missing key.
                return next((e["a"][1] for e in v if e["a"][0]["k"] == x), 0)
            elif kind == "payload":
                # A different constructor contributes no members.
                v = v["a"][0] if v["k"] == x else []
                t = self.typed(self.decls[t[1]]["args"][x][0][1])
            elif t[0] == TUPLE:
                v, t = v["a"][x], self.typed(t[1][x])
            else:
                i = [n for n, _ in self.fields(t[1])].index(x)
                v, t = v["a"][i], self.fields(t[1])[i][1]
        if o.member is not None:
            return ("b", any(frozen(e) == o.member for e in v))
        return frozen(v)

    # Text

    def path(self, name: str) -> str:
        """A name of an imported unit is reached through the name of the unit."""
        if "#" not in name:
            return name
        unit, _, x = name.rpartition("#")
        return f"{unit.rsplit('/', 1)[-1].removesuffix('.spock')}::{x}"

    def type_name(self, t: Type) -> str:
        if t[0] == RANGE:
            return f"{t[1]}..={t[2]}"
        return self.path(self.decls[t[1]]["name"])

    def constant(self, v: Any, t: Type, names: dict[tuple[Type, Any], str]) -> str:
        """A value in Spock. An element of an index type takes the name of its variable, if it has one."""
        if (t, v) in names:
            return names[t, v]
        match t[0]:
            case 1:
                return "true" if v[1] else "false"
            case 2 | 3 | 4:
                return str(v) if v >= 0 else f"({v})"
            case 11:
                return "None" if v[1] == 0 else f"Some({self.constant(v[2], self.typed(t[1]), names)})"
            case 13:
                return f"({', '.join(self.constant(x, self.typed(u), names) for x, u in zip(v[2:], t[1], strict=True))})"
            case 10:
                d = self.decls[t[1]]
                if d["kind"] == "atoms":
                    return f"<{d['labels'][v[1]]}>"  # an atom has no name in a source, so a variable must stand for it
                if d["kind"] == "struct":
                    raise Unsupported(f"a value of the struct {d['name']}")
                args = [self.constant(x, self.typed(u), names) for x, (_, u) in zip(v[2:], d["args"][v[1]], strict=True)]
                if any(n for n, _ in d["args"][v[1]]):
                    raise Unsupported(f"named arguments in {d['name']}")
                name = self.constructor(t, v[1])
                return f"{name}({', '.join(args)})" if args else name
        raise Unsupported(f"type {t}")

    def text(self, o: Seen, names: dict[tuple[Type, Any], str]) -> str:
        said = "self"
        for kind, x, t in o.path:
            if kind == "payload":
                said = f"match {said} {{ {self.constructor(t, x)}(items) => items, _ => {{}} }}"
            elif kind == "payload_keys":
                plain = ", ".join(self.constructor(t, tag) for tag in x)
                said = f"({said}.keys() - {{{plain}}})"
            elif kind == "count":
                key = self.constructor(t, x)
                said = f"(if {said}.contains_key({key}) {{ {said}[{key}] }} else {{ 0 }})"
            else:
                said += f"[{self.constant(x, t, names)}]" if kind == "at" else f".{x}"
        return said if o.member is None else f"{self.constant(o.member, o.of, names)} in {said}"

    def constructor(self, t: Type, tag: int) -> str:
        d = self.decls[t[1]]
        return f"{self.path(d['name'])}::{d['labels'][tag].rpartition('#')[2]}"

    # Elements of index types

    def inside(self, v: Any, t: Type) -> list[tuple[Type, Any]]:
        """The elements of index types in a value, each once, first one first."""
        if t in self.indices:
            return [(t, v)]
        found: list[tuple[Type, Any]] = []
        if t[0] == OPT and v[1] == 1:
            found = self.inside(v[2], self.typed(t[1]))
        elif t[0] == TUPLE:
            found = [e for x, u in zip(v[2:], t[1], strict=True) for e in self.inside(x, self.typed(u))]
        elif t[0] == DATA:
            found = [e for x, (_, u) in zip(v[2:], self.decls[t[1]]["args"][v[1]], strict=True)
                     for e in self.inside(x, self.typed(u))]
        return list(dict.fromkeys(found))

    def elements(self, cube: Cube) -> list[tuple[Type, Any]]:
        """The elements that a cube is about. An integer among many allowed values is a number and no element."""
        found: list[tuple[Type, Any]] = []
        for x in cube.literals:
            for kind, k, t in x.seen.path:
                if kind == "at":
                    found += self.inside(k, t)
            if x.seen.member is not None:
                found += self.inside(x.seen.member, x.seen.of)
            if isinstance(x.allowed, frozenset) and (len(x.allowed) == 1 or x.seen.type[0] != RANGE):
                for v in sorted(x.allowed, key=repr):
                    found += self.inside(v, x.seen.type)
        return list(dict.fromkeys(found))

    def replace(self, v: Any, t: Type, to: dict[tuple[Type, Any], Any]) -> Any:
        if t in self.indices:
            return to.get((t, v), v)
        if t[0] == OPT and v[1] == 1:
            return ("c", 1, self.replace(v[2], self.typed(t[1]), to))
        if t[0] == TUPLE:
            return ("c", 0, *(self.replace(x, self.typed(u), to) for x, u in zip(v[2:], t[1], strict=True)))
        if t[0] == DATA:
            return ("c", v[1], *(self.replace(x, self.typed(u), to)
                                 for x, (_, u) in zip(v[2:], self.decls[t[1]]["args"][v[1]], strict=True)))
        return v

    def renamed(self, x: Literal, to: dict[tuple[Type, Any], Any]) -> Literal:
        o = x.seen
        path = tuple((k, self.replace(v, t, to), t) if k == "at" else (k, v, t) for k, v, t in o.path)
        member = None if o.member is None else self.replace(o.member, o.of, to)
        allowed = (frozenset(self.replace(v, o.type, to) for v in x.allowed) if isinstance(x.allowed, frozenset) else x.allowed)
        return Literal(Seen(path, member, o.of, o.type), allowed)

    def instances(self, cube: Cube) -> list[tuple[Literal, ...]]:
        """The cube for every choice of different elements."""
        elements = self.elements(cube)
        kinds = list(dict.fromkeys(t for t, _ in elements))
        choices = []
        for t in kinds:
            mine = [v for u, v in elements if u == t]
            rows = itertools.permutations(self.values(t) or [], len(mine))
            if cube.ordered and t[0] == RANGE:
                rows = [r for r in rows if all((a < b) == (x < y) for (a, x), (b, y) in
                                               itertools.combinations(zip(mine, r, strict=True), 2))]
            choices.append([{(t, a): b for a, b in zip(mine, r, strict=True)} for r in rows])
        out = []
        for maps in itertools.product(*choices):
            to = {k: v for m in maps for k, v in m.items()}
            out.append(tuple(self.renamed(x, to) for x in cube.literals))
        return list(dict.fromkeys(out))

    def literal(self, x: Literal, names: dict[tuple[Type, Any], str], holds: bool) -> str:
        """The literal, or its negation."""
        said, t = self.text(x.seen, names), x.seen.type
        if not isinstance(x.allowed, frozenset):
            lo, hi = x.allowed
            parts = ([f"{said} >= {lo}"] if holds else [f"{said} < {lo}"]) if lo is not None else []
            parts += ([f"{said} <= {hi}"] if holds else [f"{said} > {hi}"]) if hi is not None else []
            return parts[0] if len(parts) == 1 else f"({(' && ' if holds else ' || ').join(parts)})"
        if t[0] == BOOL:
            yes = (TRUE in x.allowed) == holds
            return said if yes else f"!({said})" if x.seen.member is not None else f"!{said}"
        every = self.values(t)
        here = [v for v in every if v in x.allowed]
        rest = [v for v in every if v not in x.allowed]
        if t[0] == RANGE and len(here) > 1 and here == every[:len(here)]:
            return f"{said} {'<=' if holds else '>'} {here[-1]}"
        if t[0] == RANGE and len(here) > 1 and here == every[-len(here):]:
            return f"{said} {'>=' if holds else '<'} {here[0]}"
        # Values with elements that have no variable cannot be listed, so say it by the ones that can.
        listed = lambda vs: all(e in names or e[0][0] == RANGE for v in vs for e in self.inside(v, t))
        positive = listed(here) and (len(here) <= len(rest) or not listed(rest))
        values, same = (here, holds) if positive else (rest, not holds)
        if not listed(values):
            raise Unsupported("a set of atoms without variables")
        words = [self.constant(v, t, names) for v in values]
        if len(words) == 1:
            return f"{said} {'==' if same else '!='} {words[0]}"
        return f"{said} in {{{', '.join(words)}}}" if same else f"!({said} in {{{', '.join(words)}}})"

    def clause(self, cube: Cube) -> str:
        """The negation of the cube, as a Boolean expression about `self`."""
        elements = self.elements(cube)
        names = {e: f"i{n}" for n, e in enumerate(elements)}
        apart = []
        for (a, b) in itertools.combinations(elements, 2):
            if a[0] == b[0]:
                sign = "!=" if not (cube.ordered and a[0][0] == RANGE) else "<" if a[1] < b[1] else ">"
                apart.append(f"{names[a]} {sign} {names[b]}")
        # The literal with the most to exclude is the conclusion, because it reads best that way.
        size = lambda x: len(x.allowed) if isinstance(x.allowed, frozenset) else 0
        *rest, last = sorted(cube.literals, key=lambda x: (size(x), x.seen.type[0] != BOOL))
        premises = apart + [self.literal(x, names, True) for x in rest]
        body = self.literal(last, names, False)
        if premises:
            body = f"({' && '.join(premises)}) ==> {body}"
        if not elements:
            return body
        def bound(e: tuple[Type, Any]) -> str:
            return f"{names[e]} in {self.type_name(e[0])}" if e[0][0] == RANGE else f"{names[e]}: {self.type_name(e[0])}"
        return f"all {', '.join(map(bound, elements))} {{ {body} }}"

    @cached_property
    def owner(self) -> str:
        return self.decls[self.state[1]]["name"]


class Sample:
    """States that a run reaches, by what they show. A set of states is an integer with a bit for each."""

    def __init__(self, language: Language) -> None:
        self.language = language
        self.states: list[Value] = []
        self.parents: list[int | None] = []
        self.known: dict[Any, int] = {}
        self.masks: list[dict[Any, int]] = [{} for _ in language.observations]

    def add(self, state: Value, parent: int | None) -> int:
        key = frozen(state)
        if key in self.known:
            return self.known[key]
        at = self.known[key] = len(self.states)
        self.states.append(state)
        self.parents.append(parent)
        for mask, v in zip(self.masks, self.language.look(state), strict=True):
            mask[v] = mask.get(v, 0) | 1 << at
        return at

    def path(self, at: int) -> list[Value]:
        """The run to this state, first state first."""
        found: list[Value] = []
        here: int | None = at
        while here is not None:
            found.append(self.states[here])
            here = self.parents[here]
        return found[::-1]

    def within(self, x: Literal) -> int:
        mask = self.masks[self.language.place[x.seen]]
        if isinstance(x.allowed, frozenset):
            return sum(mask.get(v, 0) for v in x.allowed)
        lo, hi = x.allowed
        return sum(m for v, m in mask.items() if (lo is None or v >= lo) and (hi is None or v <= hi))

    def hit(self, cube: Cube) -> int | None:
        """A state that an instance of the cube has, so that its clause is false."""
        for literals in self.language.instances(cube):
            here = (1 << len(self.states)) - 1
            for x in literals:
                here &= self.within(x)
                if not here:
                    break
            if here:
                return (here & -here).bit_length() - 1
        return None


class Shades:
    """The parts of one state under every renaming of its elements, to ask quickly whether a cube of them has a known state.

    A renaming of the elements of a smaller cube is a part of one of all elements, so the renamings are made once."""

    def __init__(self, language: Language, whole: tuple[Literal, ...], samples: list[Sample]) -> None:
        elements = language.elements(Cube(whole))
        self.mentions = [frozenset(language.elements(Cube((x,)))) for x in whole]
        choices = []
        for t in dict.fromkeys(t for t, _ in elements):
            mine = [v for u, v in elements if u == t]
            choices.append([{(t, a): b for a, b in zip(mine, row, strict=True)}
                            for row in itertools.permutations(language.values(t) or [], len(mine))])
        # For each renaming the pairs of integers that change their order, and for each literal its masks by value.
        self.rows: list[tuple[list[frozenset[Any]], list[list[tuple[dict[Any, int], bool]]]]] = []
        self.language, self.types = language, [x.seen.type for x in whole]
        self.moves: list[dict[Any, Any]] = []
        self.full = [(1 << len(s.states)) - 1 for s in samples]
        self.moving = [any(language.inside(v, x.seen.type) for v in x.allowed) if isinstance(x.allowed, frozenset) else False
                       for x in whole]
        for maps in itertools.product(*choices):
            to = {k: v for m in maps for k, v in m.items()}
            turned = [frozenset((a, b)) for a, b in itertools.combinations(to, 2)
                      if a[0] == b[0] and a[0][0] == RANGE and (a[1] < b[1]) != (to[a] < to[b])]
            places = [language.place[language.renamed(Literal(x.seen, frozenset()), to).seen] for x in whole]
            self.rows.append((turned, [[s.masks[p] for p in places] for s in samples]))
            self.moves.append(to)

    def free(self, kept: dict[int, Literal], ordered: bool) -> bool:
        """Has no known state the cube of these literals, or one of its renamings?"""
        about = frozenset().union(*(self.mentions[i] for i in kept)) if ordered else frozenset()
        for (turned, tables), to in zip(self.rows, self.moves, strict=True):
            if ordered and any(pair <= about for pair in turned):
                continue
            for here, masks in zip(self.full, tables, strict=True):
                for i, x in kept.items():
                    mask, allowed = masks[i], x.allowed
                    if isinstance(allowed, frozenset):
                        if self.moving[i]:
                            allowed = [self.language.replace(v, self.types[i], to) for v in allowed]
                        some = 0
                        for v in allowed:
                            some |= mask.get(v, 0)
                    else:
                        lo, hi = allowed
                        some = sum(m for v, m in mask.items() if (lo is None or v >= lo) and (hi is None or v <= hi))
                    here &= some
                    if not here:
                        break
                if here:
                    return False
        return True


def matches(literals: tuple[Literal, ...], shown: dict[Seen, Any]) -> bool:
    for x in literals:
        v = shown[x.seen]
        if isinstance(x.allowed, frozenset):
            if v not in x.allowed:
                return False
        elif (x.allowed[0] is not None and v < x.allowed[0]) or (x.allowed[1] is not None and v > x.allowed[1]):
            return False
    return True


def shown(language: Language, state: Value) -> dict[Seen, Any]:
    return dict(zip(language.observations, language.look(state), strict=True))
