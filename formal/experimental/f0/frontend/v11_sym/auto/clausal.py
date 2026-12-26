"""A predicate of the source as several, which together say the same.

    self.balanced() && (p1 || p2)    with    let p1 = all i in t.pos + 1..N { !self.active[i] } && t.q == rest;

is three: that the counts balance, and one for each half of `p1`, "or `p2`". The writer compares a state with every invariant, and one
with a conjunction below a disjunction has a case for each way in which it can hold. Said in parts, a step cites the one that
it needs. Only the form of the source decides. A conjunction below a disjunction or an implication is split, and names of `let` and
calls of other predicates of the state are followed for that. One that is at the top anyway stays whole, because it has no such cases
and each part costs the writer some time. A part that is wrong here proves nothing, because the declared invariants have to
follow from the parts.
"""
from typing import Any

from guards import bound, kind, variable
from syntax import Node, Syntax, taken

Scope = frozenset[str]
Lets = dict[str, tuple[Node, "Lets", Scope]]  # by name: the value, and what was in scope there


def simple(e: Node) -> bool:
    """A value or a test of values. Never move a call, index or arithmetic operation ahead of its guard."""
    k, v = kind(e)
    if k in ("Path", "SelfValue", "Int", "Bool"):
        return True
    if k == "Field":
        return simple(v["base"])
    if k == "Unary":
        return v["op"] == "Not" and simple(v["operand"])
    return k == "Binary" and v["op"] in ("Eq", "Ne") and simple(v["lhs"]) and simple(v["rhs"])


class Clausal:
    def __init__(self, graph: Node, owner: str, most: int) -> None:
        self.syntax, self.owner, self.most = Syntax(), owner, most
        entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
        self.methods = {f["name"]["text"]: f for item in entry["ast"]["items"] if item.get("Impl", {}).get("ty", {}).get("text") == owner
                        for f in item["Impl"]["items"] if f["kind"] == "Fn" and not f["params"] and f["self_param"]}

    def of(self, path: str) -> list[Node]:
        """The parts of OWNER::NAME, or none if it has only one or too many, or is not a predicate of the state in the entry."""
        owner, _, name = path.rpartition("::")
        f = self.methods.get(name) if owner == self.owner else None
        parts = self.block(f["body"], {}, frozenset(), (name,), False) if f else []
        return [self.renewed(p) for p in parts] if 1 < len(parts) <= self.most else []

    def block(self, b: Node, lets: Lets, scope: Scope, calls: tuple[str, ...], below: bool) -> list[Node]:
        lets = dict(lets)
        for s in b["stmts"]:
            (what, x), = s.items()
            name = variable(x["pattern"]) if what == "Let" else None
            if name is None or name in scope:
                return [self.syntax.expr({"Block": b})]
            lets[name] = (x["value"], dict(lets), scope)
            scope |= {name}
        return [self.under(b["stmts"], p) for p in self.parts(b["tail"], lets, scope, calls, below)]

    def under(self, stmts: list[Node], tail: Node) -> Node:
        """The part below those `let` that it uses. The writer evaluates each, used or not."""
        used, kept = taken(tail), []
        for s in reversed(stmts):
            if variable(s["Let"]["pattern"]) in used:
                kept.insert(0, s)
                used |= taken(s["Let"]["value"])
        return self.syntax.expr({"Block": {**self.syntax.block(tail), "stmts": kept}}) if kept else tail

    def parts(self, e: Node, lets: Lets, scope: Scope, calls: tuple[str, ...], below: bool) -> list[Node]:
        k, v = kind(e)
        s, found = self.syntax, [e]
        if k == "Binary" and v["op"] in ("And", "Or", "Implies"):
            below = below or v["op"] != "And"
            right = self.parts(v["rhs"], lets, scope, calls, below)
            if v["op"] == "Implies":
                found = [s.two("Implies", v["lhs"], b) for b in right]
            else:
                left = self.parts(v["lhs"], lets, scope, calls, below)
                if v["op"] == "And":
                    found = [*left, *right]
                elif len(left) > 1 and len(right) == 1 and simple(right[0]):
                    # A shared guard may decide every clause before the writer needs the individual tests.
                    found = [s.two("Or", right[0], a) for a in left]
                else:
                    found = [s.two("Or", a, b) for a in left for b in right]
                found = found if below or len(found) > 2 else [e]
        elif k == "Quant" and v["quant"] == "All":
            names = [variable(b["pattern"]) for b in v["binders"]]
            if all(n is not None and n not in scope for n in names):
                inner = self.block(v["body"], lets, scope | frozenset(names), calls, below)
                found = [s.expr({"Quant": {**v, "body": s.block(p)}}) for p in inner]
        elif k == "Block":
            found = self.block(v, lets, scope, calls, below)
        elif k == "Path" and (name := variable(e)) in lets:
            value, before, there = lets[name]
            if not taken(value) & (scope - there):  # no name in it means something else here
                found = self.parts(value, before, there, calls, below)
        elif k == "Method" and v["receiver"]["kind"] == "SelfValue" and not v["args"] and v["method"]["text"] not in calls:
            f = self.methods.get(name := v["method"]["text"])
            if f and not (taken(f["body"]) - bound(f["body"])) & scope:
                found = self.block(f["body"], {}, frozenset(), (*calls, name), below)
                found = found if len(found) > 1 else [e]
        return found if len(found) <= self.most else [e]

    def renewed(self, x: Any) -> Any:
        """A copy with spans of its own."""
        if isinstance(x, dict):
            return {k: self.syntax.span() if k == "span" or k.endswith("_span") and v else self.renewed(v) for k, v in x.items()}
        return [self.renewed(v) for v in x] if isinstance(x, list) else x
