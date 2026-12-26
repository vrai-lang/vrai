"""Optional invariant guesses from the choices in action guards."""
import json
from collections.abc import Iterator
from itertools import islice

from syntax import inside, kind
from terms import Terms


def witnesses(graph: bytes, model: str, owner: str, next_: str, limit: int) -> Iterator[bytes]:
    """One nonempty filtered domain at a time, on a separate graph for safety."""
    source = json.loads(graph)
    items = next(f for f in source["files"] if f["path"] == source["entry"])["ast"]["items"]
    selected = next(i["Model"] for i in items if "Model" in i and i["Model"]["name"]["text"] == model)
    inv = next((e["Set"]["value"] for e in selected["entries"]
                if "Set" in e and e["Set"]["key"]["text"] == "invariants"), None)
    if inv is None or kind(inv)[0] != "Seq":
        return
    terms = Terms(source, owner, next_)
    s = terms.s
    used = {e["text"] for e in inside(source) if isinstance(e.get("text"), str)}
    name = next(n for i in range(len(used) + 1) if (n := f"enabled_{i}") not in used)
    inv["kind"]["Seq"].append(s.expr({"Path": s.path(owner, name)}))
    for term in islice(terms.found.values(), limit):
        tag, method = kind(term)
        if tag != "Method" or method["method"]["text"] != "len":
            continue
        tag, domain = kind(method["receiver"])
        if tag != "SetOf" or domain["filter"] is None:
            continue
        f = s.method(name, s.two("Gt", term, s.integer(0)))
        f["ret"]["kind"]["Path"][0]["segments"][0]["text"] = "Bool"
        items.append(s.impl(owner, [f]))
        yield json.dumps(source, separators=(",", ":")).encode()
        items.pop()
