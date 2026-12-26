"""What `init` requires of its choices, said of the state that it makes.

    any a in 0..=9, b in 0..=9 { require a + b <= 9; State { left: a, right: b } }

suggests `self.left + self.right <= 9`. This holds of every start by its source. Whether steps keep it is for the writer to find.
A guard about a choice that the state does not show is left out.
"""
from typing import Any, Iterator

from syntax import Node, Syntax

Names = dict[str, Node]


def kind(e: Any) -> tuple[str, Any]:
    k = e["kind"]
    return next(iter(k.items())) if isinstance(k, dict) else (k, None)


def variable(p: Any) -> str | None:
    """The name of an expression or a pattern that is one name."""
    k, v = kind(p)
    return v["segments"][0]["text"] if k == "Path" and len(v["segments"]) == 1 else None


def bound(node: Any) -> set[str]:
    """Every name that something inside binds."""
    found: set[str] = set()
    todo = [node]
    while todo:
        x = todo.pop()
        if isinstance(x, dict):
            if isinstance(x.get("pattern"), dict) and (name := variable(x["pattern"])):
                found.add(name)
            todo += x.values()
        elif isinstance(x, list):
            todo += x
    return found


def conjuncts(e: Node) -> list[Node]:
    k, v = kind(e)
    return [*conjuncts(v["lhs"]), *conjuncts(v["rhs"])] if k == "Binary" and v["op"] == "And" else [e]


class Projection:
    def __init__(self, function: Node) -> None:
        self.syntax, self.local = Syntax(), bound(function["body"])
        self.found: list[Node] = []
        self.block(function["body"], [], {})

    # The ways through `init`

    def block(self, b: Node, guards: list[Node], lets: Names) -> None:
        guards, lets = list(guards), dict(lets)
        for s in b["stmts"]:
            (what, x), = s.items()
            if what == "Let" and (name := variable(x["pattern"])):
                lets[name] = x["value"]
            elif what == "Require":
                guards += conjuncts(x["cond"])
        if b["tail"] is not None:
            self.end(b["tail"], guards, lets, None)

    def end(self, e: Node, guards: list[Node], lets: Names, alias: str | None) -> None:
        k, v = kind(e)
        if k == "Path" and (name := variable(e)) in lets:
            self.end(lets[name], guards, {x: y for x, y in lets.items() if x != name}, name)
        elif k == "Block":
            self.block(v, guards, lets)
        elif k == "If":
            self.block(v["then"], [*guards, *conjuncts(v["cond"])], lets)
            if v["otherwise"] is not None:
                self.end(v["otherwise"], guards, lets, None)
        elif k == "Any":
            for b in self.blocks(v["body"]):
                self.block(b, guards, lets)
        elif k == "Struct" and v["base"] is None:
            self.state(v["fields"], guards, lets, alias)

    @staticmethod
    def blocks(body: Any) -> Iterator[Node]:
        """The body of an `any` is one block, or a list of alternatives."""
        if isinstance(body, dict) and "Block" in body:
            yield body["Block"]
        elif isinstance(body, dict):
            for xs in body.values():
                for e in xs if isinstance(xs, list) else []:
                    yield {"stmts": [], "tail": e}

    def state(self, fields: list[Any], guards: list[Node], lets: Names, alias: str | None) -> None:
        s = self.syntax
        shown: Names = {}
        for name, value in fields:
            choice = name["text"] if value is None else variable(value)
            if choice is not None and choice in self.local:
                shown.setdefault(choice, s.field(s.expr("SelfValue"), name["text"]))
        if alias is not None:
            shown[alias] = s.expr("SelfValue")
        for g in guards:
            said = self.said(g, shown, lets, frozenset())
            if said is not None:
                self.found.append(said)

    # The guard, about the state

    def said(self, e: Any, shown: Names, lets: Names, inner: frozenset[str]) -> Any:
        """A copy with new spans, or nothing if it speaks of a choice that the state does not show."""
        if isinstance(e, list):
            xs = [self.said(x, shown, lets, inner) for x in e]
            return None if any(x is None and y is not None for x, y in zip(xs, e, strict=True)) else xs
        if not isinstance(e, dict):
            return e
        if "kind" in e and (name := variable(e) if isinstance(e["kind"], dict) else None) in self.local and name not in inner:
            if name in shown:
                return self.said(shown[name], {}, {}, self.local_())
            # A name for a value without a choice in it stands for that value.
            return self.said(lets[name], shown, {k: v for k, v in lets.items() if k != name}, inner) if name in lets else None
        inner = inner | frozenset(bound(e)) if {"binders"} & e.keys() else inner
        out = {}
        for k, x in e.items():
            out[k] = self.syntax.span() if k == "span" else self.said(x, shown, lets, inner)
            if out[k] is None and x is not None:
                return None
        return out

    def local_(self) -> frozenset[str]:
        return frozenset(self.local)


def projected(graph: Node, init: tuple[str, str]) -> list[Node]:
    """The guards of the action OWNER::NAME of the entry, about `self`. Each once, in the order of the source."""
    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    found: dict[str, Node] = {}
    for item in entry["ast"]["items"]:
        for f in item.get("Impl", {}).get("items", []) if item.get("Impl", {}).get("ty", {}).get("text") == init[0] else []:
            if f["name"]["text"] == init[1]:
                for e in Projection(f).found:
                    found.setdefault(shape(e), e)
    return list(found.values())


def shape(x: Any) -> str:
    """The tree without its spans."""
    if isinstance(x, dict):
        return "{" + ",".join(f"{k}:{shape(v)}" for k, v in sorted(x.items()) if k != "span") + "}"
    return "[" + ",".join(map(shape, x)) + "]" if isinstance(x, list) else repr(x)


def intervals(graph: Node, owner: str) -> Iterator[tuple[str, str, bool]]:
    """Candidate inclusive endpoints and whether the source uses their midpoint."""
    def field(e: Node) -> str | None:
        k, f = kind(e)
        return f["field"]["text"] if k == "Field" and f["base"]["kind"] == "SelfValue" else None

    def walk(x: Any) -> Iterator[tuple[str, str, bool]]:
        if isinstance(x, list):
            for e in x:
                yield from walk(e)
        elif isinstance(x, dict):
            b = x.get("Binary")
            if isinstance(b, dict) and b.get("op") == "Div" and b["rhs"]["kind"] == {"Int": 2}:
                k, v = kind(b["lhs"])
                if k == "Binary" and v["op"] == "Add":
                    lo, hi = field(v["lhs"]), field(v["rhs"])
                    if lo and hi and lo != hi:
                        yield lo, hi, True
                        yield hi, lo, True
            elif isinstance(b, dict) and b.get("op") in ("Le", "Ge", "Lt", "Gt"):
                a, c = field(b["lhs"]), field(b["rhs"])
                if a and c and a != c:
                    lo, hi = (a, c) if b["op"] in ("Le", "Gt") else (c, a)
                    yield lo, hi, False
            for e in x.values():
                yield from walk(e)

    entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
    for item in entry["ast"]["items"]:
        impl = item.get("Impl")
        if impl and impl["ty"]["text"] == owner:
            yield from walk(impl["items"])
