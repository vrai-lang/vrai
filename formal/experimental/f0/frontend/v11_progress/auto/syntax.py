"""Surface syntax as the trees that `Surface/Json.lean` reads: how to take one apart, and how to write a function of a state.

A span only serves messages. Every node that is made here gets one past the end of any file.
"""
from typing import Any, Iterator

Node = dict[str, Any]
FAR = 1 << 28


def kind(e: Any) -> tuple[str, Any]:
    k = e["kind"]
    return next(iter(k.items())) if isinstance(k, dict) else (k, None)


def shape(x: Any) -> str:
    """The tree without its spans, to tell whether two are the same."""
    if isinstance(x, dict):
        return "{" + ",".join(f"{k}:{shape(v)}" for k, v in sorted(x.items()) if k != "span") + "}"
    return "[" + ",".join(map(shape, x)) + "]" if isinstance(x, list) else repr(x)


def inside(x: Any) -> Iterator[Node]:
    """Every node of the tree."""
    todo = [x]
    while todo:
        x = todo.pop()
        if isinstance(x, dict):
            yield x
            todo += x.values()
        elif isinstance(x, list):
            todo += x


def variable(e: Any) -> str | None:
    """The name of an expression or a pattern that is one name."""
    if not isinstance(e, dict) or not isinstance(e.get("kind"), dict):
        return None
    k, v = kind(e)
    return v["segments"][0]["text"] if k == "Path" and isinstance(v, dict) and len(v["segments"]) == 1 else None  # a type has a list


def names(x: Any) -> set[str]:
    return {n for e in inside(x) if (n := variable(e))}


def about_self(x: Any) -> bool:
    return any(e.get("kind") == "SelfValue" for e in inside(x))


def conjuncts(e: Node) -> list[Node]:
    k, v = kind(e)
    return [*conjuncts(v["lhs"]), *conjuncts(v["rhs"])] if k == "Binary" and v["op"] == "And" else [e]


class Syntax:
    """Makes nodes. Each method gives an expression unless it says otherwise."""

    def __init__(self) -> None:
        self.at = FAR

    def span(self) -> Node:
        self.at += 2
        return {"lo": self.at, "hi": self.at + 1}

    def ident(self, text: str) -> Node:
        return {"text": text, "span": self.span()}

    def path(self, *names: str) -> Node:
        return {"segments": [self.ident(x) for x in names], "span": self.span()}

    def expr(self, kind_: Any) -> Node:
        return {"kind": kind_, "span": self.span()}

    def name(self, name: str) -> Node:
        return self.expr({"Path": self.path(name)})

    def block(self, tail: Node) -> Node:
        return {"stmts": [], "tail": tail, "span": self.span()}

    def integer(self, n: int) -> Node:
        return self.expr({"Int": n})

    def two(self, op: str, a: Node, b: Node) -> Node:
        return self.expr({"Binary": {"op": op, "lhs": a, "rhs": b}})

    def no(self, e: Node) -> Node:
        return self.expr({"Unary": {"op": "Not", "operand": e}})

    def field(self, name: str) -> Node:
        return self.expr({"Field": {"base": self.expr("SelfValue"), "field": self.ident(name)}})

    def index(self, base: Node, key: Node) -> Node:
        return self.expr({"Index": {"base": base, "index": key}})

    def size(self, e: Node) -> Node:
        return self.expr({"Method": {"receiver": e, "method": self.ident("len"), "args": []}})

    def one_if(self, e: Node) -> Node:
        return self.expr({"If": {"cond": e, "then": self.block(self.integer(1)), "otherwise":
                                 self.expr({"Block": self.block(self.integer(0))})}})

    def chosen(self, name: str, domain: Node, filter_: Node | None) -> Node:
        """The elements of a domain that satisfy a condition."""
        binder = {"pattern": {"kind": {"Path": self.path(name)}, "span": self.span()}, "domain": domain, "span": self.span()}
        return self.expr({"SetOf": {"binders": [binder], "filter": filter_, "value": self.name(name)}})

    def copy(self, x: Any, put: dict[str, Node]) -> Any:
        """The tree with spans of its own, and with these expressions in the place of names that nothing inside binds."""
        if isinstance(x, list):
            return [self.copy(y, put) for y in x]
        if not isinstance(x, dict):
            return x
        if "kind" in x and (n := variable(x)) in put:
            return self.copy(put[n], {})
        if isinstance(x.get("binders"), list):
            bound = {n for b in x["binders"] if (n := variable(b.get("pattern")))}
            put = {k: v for k, v in put.items() if k not in bound}
        return {k: self.span() if k == "span" else self.copy(v, put) for k, v in x.items()}

    def method(self, name: str, body: Node) -> Node:
        """An item of an `impl`: an integer function of `self`."""
        ret = {"kind": {"Path": [self.path("Int"), []]}, "span": self.span()}
        return {"name": self.ident(name), "kind": "Fn", "is_spec": False, "params": [], "type_params": [],
                "self_param": {"mode": "Move", "span": self.span()}, "ret": ret, "body": self.block(body), "span": self.span()}

    def impl(self, owner: str, methods: list[Node]) -> Node:
        """An item of a file."""
        return {"Impl": {"ty": self.ident(owner), "items": methods, "span": self.span(), "trait_args": [], "trait_path": None,
                         "ty_args": [], "type_params": []}}
