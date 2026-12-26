"""Predicates as surface syntax, put into a source graph without its text.

A proposal has to work from the graph of a request alone, so its predicates are written as the syntax tree that the decoder of
`Surface/Json.lean` reads, and not as text for the parser. Spans only serve messages. Each node gets one of its own past the end
of the file, so that none is taken for a node of the source.
"""
import copy
import sys
from collections import deque
from pathlib import Path
from typing import Any

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "synthesis"))
from language import BOOL, CAP, DATA, INT, MAP, RANGE, SEQ, SET, TUPLE, Cube, Language, Literal, Seen, Type, Unsupported  # noqa: E402

Node = dict[str, Any]
FAR = 1 << 28


class Syntax:
    """Makes nodes. Every method returns an expression unless it says otherwise."""

    def __init__(self) -> None:
        self.at = FAR

    def span(self) -> Node:
        self.at += 2
        return {"lo": self.at, "hi": self.at + 1}

    def ident(self, text: str) -> Node:
        return {"text": text, "span": self.span()}

    def path(self, name: str) -> Node:
        return {"segments": [self.ident(x) for x in name.split("::")], "span": self.span()}

    def expr(self, kind: Any) -> Node:
        return {"kind": kind, "span": self.span()}

    def name(self, name: str) -> Node:
        return self.expr({"Path": self.path(name)})

    def block(self, tail: Node) -> Node:
        return {"stmts": [], "tail": tail, "span": self.span()}

    def integer(self, n: int) -> Node:
        return self.expr({"Int": n}) if n >= 0 else self.expr({"Unary": {"op": "Neg", "operand": self.expr({"Int": -n})}})

    def boolean(self, b: bool) -> Node:
        return self.expr({"Bool": b})

    def no(self, e: Node) -> Node:
        return self.expr({"Unary": {"op": "Not", "operand": e}})

    def two(self, op: str, a: Node, b: Node) -> Node:
        return self.expr({"Binary": {"op": op, "lhs": a, "rhs": b}})

    def join(self, op: str, es: list[Node]) -> Node:
        first, *rest = es
        for e in rest:
            first = self.two(op, first, e)
        return first

    def field(self, base: Node, name: str) -> Node:
        return self.expr({"Field": {"base": base, "field": self.ident(name)}})

    def part(self, base: Node, i: int) -> Node:
        """A part of a tuple. For the decoder this is no field, though the source writes both with a dot."""
        return self.expr({"Component": {"base": base, "index": i, "index_span": self.span()}})

    def index(self, base: Node, key: Node) -> Node:
        return self.expr({"Index": {"base": base, "index": key}})

    def call(self, callee: str, args: list[Node]) -> Node:
        return self.expr({"Call": {"callee": self.name(callee), "args": [{"name": None, "value": a} for a in args]}})

    def set(self, es: list[Node]) -> Node:
        return self.expr({"Set": es})

    def payload(self, value: Node, constructor: str, binder: str) -> Node:
        """A set in one positional constructor, empty for all other cases."""
        name = {"kind": {"Path": self.path(binder)}, "span": self.span()}
        pattern = {"kind": {"Positional": [self.path(constructor), [name]]}, "span": self.span()}
        arms = [{"pattern": pattern, "guard": None, "body": self.name(binder), "span": self.span()},
                {"pattern": {"kind": "Wild", "span": self.span()}, "guard": None, "body": self.set([]), "span": self.span()}]
        return self.expr({"Match": {"scrutinee": value, "arms": arms}})

    def size(self, e: Node) -> Node:
        return self.expr({"Method": {"receiver": e, "method": self.ident("len"), "args": []}})

    def range(self, lo: int, hi: int) -> Node:
        return self.expr({"Range": {"lo": self.integer(lo), "hi": self.integer(hi), "inclusive": True}})

    def typed(self, name: str) -> Node:
        """A type."""
        return {"kind": {"Path": [self.path(name), []]}, "span": self.span()}

    def binder(self, name: str, domain: Node) -> Node:
        """A binder of a quantifier or a comprehension, with a domain from `within`."""
        return {"pattern": {"kind": {"Path": self.path(name)}, "span": self.span()}, "domain": domain, "span": self.span()}

    def all(self, binders: list[Node], body: Node) -> Node:
        return self.expr({"Quant": {"quant": "All", "binders": binders, "body": self.block(body)}})

    def chosen(self, name: str, domain: Node, filter_: Node) -> Node:
        """The elements of a domain that satisfy a condition."""
        return self.expr({"SetOf": {"binders": [self.binder(name, domain)], "filter": filter_, "value": self.name(name)}})

    def method(self, name: str, body: Node) -> Node:
        """An item of an `impl`: a predicate of `self`."""
        return {"name": self.ident(name), "kind": "Fn", "is_spec": False, "params": [], "type_params": [],
                "self_param": {"mode": "Move", "span": self.span()}, "ret": self.typed("Bool"), "body": self.block(body),
                "span": self.span()}

    def model(self, name: str, base: str, invariants: list[str]) -> Node:
        """An item: the model with other invariants."""
        entry = {"Set": {"key": self.ident("invariants"), "value": self.expr({"Seq": [self.name(x) for x in invariants]}),
                         "span": self.span()}}
        return {"Model": {"name": self.ident(name), "base": self.ident(base), "entries": [entry], "span": self.span()}}

    def impl(self, owner: str, methods: list[Node]) -> Node:
        return {"Impl": {"ty": self.ident(owner), "items": methods, "span": self.span(), "trait_args": [], "trait_path": None,
                         "ty_args": [], "type_params": []}}


def within(n: int) -> int:
    """An `Int` has 64 bits. A source with a greater number in it does not load."""
    if not -(1 << 63) <= n < 1 << 63:
        raise Unsupported(f"{n} is no Int")
    return n


def taken(graph: Node) -> set[str]:
    """Every name in the graph, so that ours are new."""
    found: set[str] = set()
    todo: list[Any] = [graph]
    while todo:
        x = todo.pop()
        if isinstance(x, dict):
            if isinstance(x.get("text"), str):
                found.add(x["text"])
            todo += x.values()
        elif isinstance(x, list):
            todo += x
    return found


def imported(graph: Node) -> dict[str, str]:
    """Shortest visible module paths from the entry, following aliases as V11Link.symbol does."""
    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    modules = {f["module"]: f for f in graph["files"] if f["module"] is not None}
    found: dict[str, str] = {}
    pending = deque([(entry, "")])
    while pending:
        unit, prefix = pending.popleft()
        for item in unit["ast"]["items"]:
            use = item.get("Use")
            if not use or use["imports"] != "Path":
                continue  # importing items does not open the module as a namespace
            module = use["module"]
            name = module["file"]["text"]
            target = modules.get("::".join([d["text"] for d in module["dirs"]] + [name]))
            if target is None or target is entry or target["path"] in found:
                continue
            path = prefix + (use["alias"]["text"] if use["alias"] else name)
            found[target["path"]] = path
            pending.append((target, path + "::"))
    return found


def fresh(stem: str, used: set[str]) -> str:
    n = 0
    while f"{stem}_{n}" in used:
        n += 1
    used.add(f"{stem}_{n}")
    return f"{stem}_{n}"


def extended(graph: Node, base: str, name: str, owner: str, asked: list[str | Node], used: set[str]) -> Node:
    """The graph with a model NAME whose invariants are these, in this order: paths of the source, or predicates of our own.
    Nothing that was there changes."""
    entry = next(i for i, f in enumerate(graph["files"]) if f["path"] == graph["entry"])
    s, paths, methods, used = Syntax(), [], [], set(used)
    for x in asked:
        if isinstance(x, str):
            paths.append(x)
            continue
        if "#" in owner:
            raise Unsupported("the state is declared in another file")
        mine = fresh("clause", used)
        methods.append(s.method(mine, x))
        paths.append(f"{owner}::{mine}")
    items = [s.impl(owner, methods)] if methods else []
    items.append(s.model(name, base, paths))
    files = [copy.copy(f) for f in graph["files"]]
    files[entry]["ast"] = {**files[entry]["ast"], "items": [*files[entry]["ast"]["items"], *items]}
    return {**graph, "files": files, "models": [*graph["models"], name], "lowered": {**graph["lowered"], name: None}}


class Written(Language):
    """The language of clauses, with a syntax tree for each. The text of a clause names it in logs and nowhere else."""

    def __init__(self, types: dict[str, Any], sample: Any, graph: Node) -> None:
        self.partial: set[tuple[str | int | None, ...]] = set()
        self.entries: set[tuple[Any, ...]] = set()
        self.units = imported(graph)
        self.sequence_paths: set[tuple[Any, ...]] = set()
        super().__init__(types, sample)
        self.trees: dict[str, Node] = {}
        self.syntax = Syntax()
        self.items = fresh("items", taken(graph))

    def path(self, name: str) -> str:
        """The qualified name of a declaration reachable through module imports."""
        unit, mark, x = name.rpartition("#")
        if not mark:
            return name
        if unit not in self.units:
            raise Unsupported(f"{name} is not imported")
        return f"{self.units[unit]}::{x}"

    def constant(self, v: Any, t: Type, names: dict[tuple[Type, Any], str]) -> str:
        """As in the base, and also a constructor whose arguments have names."""
        if (t, v) not in names and t[0] == DATA and self.decls[t[1]]["kind"] == "variant":
            d = self.decls[t[1]]
            args = [(n, self.constant(x, self.typed(u), names)) for x, (n, u) in zip(v[2:], d["args"][v[1]], strict=True)]
            if any(n for n, _ in args):
                return f"{self.constructor(t, v[1])} {{ {', '.join(f'{n}: {x}' for n, x in args)} }}"
        return super().constant(v, t, names)

    def keys(self, t: Type) -> None:
        """An element of a set is as good as a key: what holds of one mostly holds of all."""
        super().keys(t)
        if t[0] == MAP:
            self.keys(self.typed(t[1]))
        elif t[0] == SET:
            e = self.typed(t[1])
            if e[0] == RANGE:
                self.indices.add(e)

    def few(self) -> None:
        """With many atoms no cube can be made in time. The conjectures of a proposal need none."""
        self.mute = ""
        try:
            super().few()
        except Unsupported as e:
            self.mute = str(e)

    def find_partial(self, t: Type, v: Any, path: tuple[str | int | None, ...]) -> None:
        """Ignore outer keys so that nested maps agree under renaming. Keep unrelated fields separate."""
        if t[0] == MAP:
            keys = self.values(self.typed(t[1]))
            if keys is None or len(keys) != len(v):
                self.partial.add(path)
            else:
                for entry in v:
                    self.find_partial(self.typed(t[2]), entry["a"][1], (*path, None))
        elif t[0] == DATA and self.decls[t[1]]["kind"] == "struct":
            for (name, u), value in zip(self.fields(t[1]), v["a"], strict=True):
                self.find_partial(u, value, (*path, name))
        elif t[0] == TUPLE:
            for i, (u, value) in enumerate(zip(t[1], v["a"], strict=True)):
                self.find_partial(self.typed(u), value, (*path, i))

    def walk(self, t: Type, v: Any, path: tuple[Any, ...]) -> None:
        """A range with too many values to list is a number, and of what has no observation at least the size is one."""
        if not path:
            self.find_partial(t, v, ())
        if t[0] == MAP and tuple(None if kind == "at" else x for kind, x, _ in path) in self.partial:
            # An integer map has no finite set of entries. A constructor without
            # arguments still names a single key, even in a sum with infinite keys.
            key = self.typed(t[1])
            if t[2][0] == INT and key[0] == DATA and self.decls[key[1]]["kind"] == "variant":
                variants = self.decls[key[1]]["args"]
                tags = tuple(i for i, args in enumerate(variants) if not args)
                if tags and len(tags) <= CAP:
                    before = len(self.observations)
                    for tag in tags:
                        self.offer(Seen((*path, ("count", tag, key)), None, None, (INT,)))
                    # Count the remaining keys together without naming their payloads.
                    if len(tags) < len(variants) and len(self.observations) == before + len(tags):
                        keys = Seen((*path, ("payload_keys", tags, key)), None, None, (SET, key))
                        self.sized = [*getattr(self, "sized", []), keys]
                    return
            # A map is represented by its list of (key, value) entries. Observe membership so that
            # a missing key, including one reached by renaming, never requires a lookup in the sample.
            pair = (TUPLE, (self.typed(t[1]), self.typed(t[2])))
            values = None if self.numbered(pair) else self.values(pair)
            if not values:
                self.skipped.append(".".join(str(p[1]) for p in path))
                return
            self.entries.add(path)
            for entry in values:
                self.offer(Seen(path, entry, pair, (BOOL,)))
            return
        if t[0] == RANGE and self.values(t) is None:
            self.offer(Seen(path, None, None, t))
            return
        if t[0] == DATA and self.decls[t[1]]["kind"] == "variant":
            # A set need not have an enumerable powerset. Ask about each element of a unary payload.
            before = len(self.observations)
            for tag, args in enumerate(self.decls[t[1]]["args"]):
                if len(args) != 1 or args[0][0] or args[0][1][0] != SET:
                    continue
                element = self.typed(args[0][1][1])
                if not self.numbered(element):
                    for item in self.values(element) or []:
                        self.offer(Seen((*path, ("payload", tag, t)), item, element, (BOOL,)))
            if len(self.observations) > before:
                return
        if t[0] == SEQ or t[0] == SET and self.values(self.typed(t[1])) is None:
            self.sized = [*getattr(self, "sized", []), Seen(path, None, None, t)]
        if t[0] == SEQ:
            # Observe membership without fixing a position or enumerating quantities.
            element = self.typed(t[1])
            if not self.numbered(element):
                self.sequence_paths.add(path)
                for member in self.values(element) or []:
                    self.offer(Seen(path, member, element, (BOOL,)))
                return
        super().walk(t, v, path)

    def sizes(self, v: Any) -> tuple[int, ...]:
        """How many elements each of these has."""
        return tuple(len(self.at(v, o)) - 1 for o in getattr(self, "sized", []))

    def symbolic(self, cube: Cube) -> bool:
        """Does the cube say something of a kind of state? One that picks out a number, a row of a table or a single state only
        excludes a point, and a proof by such clauses would be a list of states in disguise."""
        for x in cube.literals:
            t = x.seen.type
            if not isinstance(x.allowed, frozenset):
                if None not in x.allowed:
                    return False
            elif t[0] == RANGE and t not in self.indices:
                every = self.values(t) or []
                if set(every[:len(x.allowed)]) != x.allowed and set(every[-len(x.allowed):]) != x.allowed:
                    return False
            elif t[0] != BOOL and t not in self.indices and self.numbered(t):
                tags = {v[1] for v in x.allowed}
                if any(v[1] in tags and v not in x.allowed for v in self.values(t) or []):
                    return False
        exact = all(isinstance(x.allowed, frozenset) and len(x.allowed) == 1 for x in cube.literals)
        return self.elements(cube) != [] or len(cube.literals) < max(2, len(self.observations)) or not exact

    def numbered(self, t: Type) -> bool:
        """Has a value of this type a number in it that is no element of an index type?"""
        match t[0]:
            case 4:
                return t not in self.indices
            case 10:
                return any(self.numbered(self.typed(u)) for args in self.decls[t[1]]["args"] for _, u in args)
            case 11:
                return self.numbered(self.typed(t[1]))
            case 13:
                return any(self.numbered(self.typed(u)) for u in t[1])
        return False

    def clause(self, cube: Cube) -> str:
        said = super().clause(cube)  # this also refuses what neither form can say, and `tree` a number that is none
        if said not in self.trees:
            self.trees[said] = self.tree(cube)
        return said

    def domain(self, t: Type) -> Node:
        """Where a variable for an element of an index type comes from."""
        s = self.syntax
        return {"In": s.range(t[1], t[2])} if t[0] == RANGE else {"Type": s.typed(self.path(self.decls[t[1]]["name"]))}

    def value(self, v: Any, t: Type, names: dict[Any, str]) -> Node:
        s = self.syntax
        if (t, v) in names:
            return s.name(names[t, v])
        match t[0]:
            case 1:
                return s.boolean(v[1])
            case 2 | 3 | 4:
                return s.integer(within(v))
            case 11:
                return s.name("None") if v[1] == 0 else s.call("Some", [self.value(v[2], self.typed(t[1]), names)])
            case 13:
                return s.expr({"Tuple": [self.value(x, self.typed(u), names) for x, u in zip(v[2:], t[1], strict=True)]})
            case 10:
                d = self.decls[t[1]]
                name = self.constructor(t, v[1])
                args = [(n, self.value(x, self.typed(u), names)) for x, (n, u) in zip(v[2:], d["args"][v[1]], strict=True)]
                if any(n for n, _ in args):
                    return s.expr({"Struct": {"base": None, "fields": [[s.ident(n), e] for n, e in args], "path": s.path(name),
                                              "type_args": []}})
                return s.call(name, [e for _, e in args]) if args else s.name(name)
        raise Unsupported(f"type {t}")

    def place_(self, o: Seen, names: dict[Any, str]) -> Node:
        """What an observation looks at, without the element of a set."""
        s, e = self.syntax, self.syntax.expr("SelfValue")
        for kind, x, t in o.path:
            if kind == "payload":
                e = s.payload(e, self.constructor(t, x), self.items)
                continue
            if kind == "payload_keys":
                keys = s.expr({"Method": {"receiver": e, "method": s.ident("keys"), "args": []}})
                return s.two("Sub", keys, s.set([s.name(self.constructor(t, tag)) for tag in x]))
            if kind == "count":
                key = s.name(self.constructor(t, x))
                present = s.expr({"Method": {"receiver": e, "method": s.ident("contains_key"),
                                             "args": [{"name": None, "value": key}]}})
                return s.expr({"If": {"cond": present, "then": s.block(s.index(e, key)),
                                      "otherwise": s.expr({"Block": s.block(s.integer(0))})}})
            e = s.field(e, x) if kind == "field" else s.part(e, x) if kind == "part" else s.index(e, self.value(x, t, names))
        if o.member is not None and o.path in self.sequence_paths:
            # Membership counts distinct elements. The size observation still uses the sequence itself.
            return s.expr({"Method": {"receiver": e, "method": s.ident("elements"), "args": []}})
        return e

    def seen(self, o: Seen, names: dict[Any, str]) -> Node:
        e = self.place_(o, names)
        if o.path in self.entries:
            s = self.syntax
            key, value = (self.value(v, t, names) for v, t in zip(o.member[2:], o.of[1], strict=True))
            present = s.two("In", key, s.expr({"Method": {"receiver": e, "method": s.ident("keys"), "args": []}}))
            return s.two("And", present, s.two("Eq", s.index(e, key), value))
        return e if o.member is None else self.syntax.two("In", self.value(o.member, o.of, names), e)

    def holds(self, x: Literal, names: dict[Any, str]) -> Node:
        """The literal. It lists the shorter side that has only values with names."""
        s, t, e = self.syntax, x.seen.type, self.seen(x.seen, names)
        if not isinstance(x.allowed, frozenset):
            lo, hi = x.allowed
            parts = [s.two("Ge", e, s.integer(within(lo)))] if lo is not None else []
            parts += [s.two("Le", e, s.integer(within(hi)))] if hi is not None else []
            return s.join("And", parts)
        if t[0] == BOOL:
            return e if ("b", True) in x.allowed else s.no(e)
        every = self.values(t) or []
        here, rest = [v for v in every if v in x.allowed], [v for v in every if v not in x.allowed]
        sayable = lambda vs: all(m in names or m[0][0] == RANGE for v in vs for m in self.inside(v, t))
        positive = sayable(here) and (len(here) <= len(rest) or not sayable(rest))
        vs = [self.value(v, t, names) for v in (here if positive else rest)]
        said = s.two("Eq", e, vs[0]) if len(vs) == 1 else s.two("In", e, s.set(vs))
        return said if positive else s.no(said)

    def tree(self, cube: Cube) -> Node:
        """No instance of the cube holds."""
        s, elements = self.syntax, self.elements(cube)
        names = {e: f"i{n}" for n, e in enumerate(elements)}
        parts = []
        for i, a in enumerate(elements):
            for b in elements[i + 1:]:
                if a[0] == b[0]:
                    op = "Ne" if not (cube.ordered and a[0][0] == RANGE) else "Lt" if a[1] < b[1] else "Gt"
                    parts.append(s.two(op, s.name(names[a]), s.name(names[b])))
        parts += [self.holds(x, names) for x in cube.literals]
        *rest, last = parts
        body = s.two("Implies", s.join("And", rest), s.no(last)) if rest else s.no(last)
        return s.all([s.binder(names[e], self.domain(e[0])) for e in elements], body) if elements else body
