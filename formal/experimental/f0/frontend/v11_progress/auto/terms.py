"""The quantities that the guards and the updates of a source suggest for a rank.

This follows `next` through the actions that it calls. What it finds is a guess. Nothing here says that a quantity falls, that it
is not negative, or even that it has a type: the writer and the kernel decide.

| In the source | The quantity |
|---|---|
| `a < b` guards a step | `b - a`, and one more for `a <= b` |
| `!s.is_empty()` guards a step | `s.len()` |
| another condition on the state | 1 while it is true |
| a condition on the state and one choice `k` | how many `k` satisfy it |
| `f: self.f - e` | `self.f`, or its size if it is a set |
| `f: self.f | e` | how many elements are not in `self.f` |
| `f: self.f.update(k, v)` | how many keys do not have `v` |
| `f: v` with a constant | 1 while `f` is not `v` |
"""
from typing import Any

from syntax import Node, Syntax, about_self, conjuncts, inside, kind, names, shape, variable

Puts = dict[str, Node]
Choices = dict[str, Node]  # a name and its domain
DEPTH = 32  # calls inside calls. An action that calls itself ends here
FLIPPED = {"Lt": "Gt", "Le": "Ge", "Gt": "Lt", "Ge": "Le"}
NEGATED = {"Lt": "Ge", "Le": "Gt", "Gt": "Le", "Ge": "Lt", "Eq": "Ne", "Ne": "Eq"}


class Terms:
    def __init__(self, graph: Node, owner: str, next_: str) -> None:
        self.s = Syntax()
        self.owner = owner
        entry = next(f for f in graph["files"] if f["path"] == graph["entry"])
        items = entry["ast"]["items"]
        self.methods = {f["name"]["text"]: f for i in items if "Impl" in i and i["Impl"]["ty"]["text"] == owner
                        for f in i["Impl"]["items"]}
        self.types = {f["name"]["text"]: f["ty"] for i in items if "Struct" in i and i["Struct"]["name"]["text"] == owner
                      for f in i["Struct"]["fields"]}
        used = {e["text"] for e in inside(graph) if isinstance(e.get("text"), str)}
        self.key = next(n for i in range(len(used) + 1) if (n := f"key_{i}") not in used)
        self.found: dict[str, Node] = {}
        if next_ in self.methods:
            self.block(self.methods[next_]["body"], {}, {}, 0)

    def add(self, term: Node) -> None:
        if about_self(term):
            self.found.setdefault(shape(term), term)

    # The ways through an action

    def block(self, b: Node, put: Puts, choices: Choices, depth: int) -> None:
        put, choices = dict(put), dict(choices)
        for stmt in b["stmts"]:
            (what, x), = stmt.items()
            if what == "Require":
                self.guard(x["cond"], True, put, choices)
            elif what == "Let" and (name := variable(x["pattern"])):
                k, v = kind(x["value"])
                put.pop(name, None)
                choices.pop(name, None)
                if k == "Call" and variable(v["callee"]) == "one_of" and len(v["args"]) == 1:
                    choices[name] = {"In": self.s.copy(v["args"][0]["value"], put)}
                else:
                    self.act(x["value"], put, choices, depth)
                    put[name] = self.s.copy(x["value"], put)
        if b["tail"] is not None:
            self.act(b["tail"], put, choices, depth)

    def state_receiver(self, e: Node, put: Puts) -> bool:
        """Follow a local back to self through record updates and actions returning the state.
        The callee suggests quantities on the original state. The proof must check the entire step.
        """
        if name := variable(e):
            e = put.get(name, e)  # already expanded at the binding
        while True:
            k, v = kind(e)
            if k == "Struct" and v["base"] is not None:
                e = v["base"]
            elif k == "Method":
                f = self.methods.get(v["method"]["text"])
                if f is None or f["kind"] != "Action":
                    return False
                tag, ret = kind(f["ret"])
                if tag != "Path" or ret[0]["segments"][-1]["text"] not in ("Self", self.owner):
                    return False
                e = v["receiver"]
            else:
                return k == "SelfValue"

    def act(self, e: Node, put: Puts, choices: Choices, depth: int) -> None:
        k, v = kind(e)
        if k == "Block":
            self.block(v, put, choices, depth)
        elif k == "If":
            self.guard(v["cond"], True, put, choices)
            self.block(v["then"], put, choices, depth)
            if v["otherwise"] is not None:
                self.guard(v["cond"], False, put, choices)
                self.act(v["otherwise"], put, choices, depth)
        elif k == "Match":
            for arm in v["arms"]:
                if kind(arm["pattern"])[0] == "Path":
                    said = self.s.two("Eq", v["scrutinee"], self.s.expr({"Path": kind(arm["pattern"])[1]}))
                    self.guard(said, True, put, choices)
                self.act(arm["body"], put, choices, depth)
        elif k == "Any":
            put, choices = dict(put), dict(choices)
            for b in v["binders"]:
                if name := variable(b["pattern"]):
                    put.pop(name, None)
                    choices[name] = self.s.copy(b["domain"], put)
            for what, body in v["body"].items():
                for x in body if what == "Arms" else [self.s.expr({"Block": body})]:
                    self.act(x, put, choices, depth)
        elif k == "Method" and depth < DEPTH and self.state_receiver(v["receiver"], put):
            f = self.methods.get(v["method"]["text"])
            if f is not None and f["kind"] == "Action" and len(f["params"]) == len(v["args"]):
                given = {p["name"]["text"]: self.s.copy(a["value"], put) for p, a in zip(f["params"], v["args"], strict=True)}
                self.block(f["body"], given, choices, depth + 1)
        elif k == "Struct" and v["base"] is not None:
            for name, value in v["fields"]:
                if value is not None:
                    self.update(name["text"], self.s.copy(value, put), choices)

    # What a guard and an update suggest

    def guard(self, cond: Node, positive: bool, put: Puts, choices: Choices) -> None:
        cond = self.s.copy(cond, put)
        for g in conjuncts(cond) if positive else [cond]:
            self.atom(g, positive, choices)

    def atom(self, g: Node, positive: bool, choices: Choices) -> None:
        s = self.s
        k, v = kind(g)
        if k == "Unary" and v["op"] == "Not":
            return self.atom(v["operand"], not positive, choices)
        free = [n for n in choices if n in names(g)]
        if k == "Binary" and v["op"] in NEGATED and not positive:
            g, positive = s.two(NEGATED[v["op"]], v["lhs"], v["rhs"]), True
            k, v = kind(g)
        said = g if positive else s.no(g)
        if len(free) == 1:
            return self.add(s.size(s.chosen(free[0], choices[free[0]], said)))
        if free:
            return
        if k == "Binary" and v["op"] in FLIPPED:
            low, high = (v["lhs"], v["rhs"]) if v["op"] in ("Lt", "Le") else (v["rhs"], v["lhs"])
            gap = s.two("Sub", high, low)
            return self.add(gap if v["op"] in ("Lt", "Gt") else s.two("Add", gap, s.integer(1)))
        if k == "Method" and v["method"]["text"] == "is_empty" and not positive:
            return self.add(s.size(v["receiver"]))
        self.add(s.one_if(said))

    def typed(self, field: str) -> tuple[str, list[Any]]:
        """The head of the type of a field, and its arguments."""
        k, v = kind(self.types[field]) if field in self.types else ("", None)
        return (v[0]["segments"][-1]["text"], v[1]) if k == "Path" else (k, [])

    def update(self, field: str, e: Node, choices: Choices) -> None:
        s, was = self.s, self.s.field(field)
        (head, args), (k, v) = self.typed(field), kind(e)
        same = lambda x: shape(x) == shape(was)
        if k == "Binary" and v["op"] == "Sub" and same(v["lhs"]):
            self.add(s.size(was) if head == "Set" else was)
        elif k == "Binary" and v["op"] == "Union" and same(v["lhs"]) and head == "Set":
            self.add(s.two("Sub", s.size(s.chosen(self.key, {"Type": args[0]}, None)), s.size(was)))
        elif k == "Method" and v["method"]["text"] == "update" and same(v["receiver"]) and head == "Map" and len(v["args"]) == 2:
            value = v["args"][1]["value"]
            if not names(value) & choices.keys() and not about_self(value):
                other = s.two("Ne", s.index(was, s.name(self.key)), value)
                self.add(s.size(s.chosen(self.key, {"Type": args[0]}, other)))
        elif not about_self(e) and not names(e) & choices.keys():
            self.add(s.one_if(s.two("Ne", was, e)))


def ranks(graph: Node, owner: str, next_: str, most: int, weights: tuple[int, ...]) -> list[Node]:
    """The ranks after zero, in the order in which they are tried: each quantity, and then two of them for each weight. With the
    weight 1 the order of the two says nothing."""
    terms = Terms(graph, owner, next_)
    s, found = terms.s, list(terms.found.values())[:most]
    pairs = [(w, i, j) for w in weights for i in range(len(found)) for j in range(len(found)) if (i < j if w == 1 else i != j)]
    heavy = lambda w, t: t if w == 1 else s.two("Mul", s.integer(w), t)
    return [*found, *(s.two("Add", heavy(w, found[i]), found[j]) for w, i, j in pairs)]
