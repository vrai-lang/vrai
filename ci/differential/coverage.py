"""Constructs of the F0029-supported fragment, read off the exporter's source graph.

A construct is reached by a case only when F0029 returned a verdict there that was compared
with the Rust engine. Presence alone counts separately, so a corpus whose F0029 runs are all
refused reports zero reach. CONSTRUCTS is the fixed denominator; a construct with no reach
is printed, never dropped.
"""
from __future__ import annotations

import json
from collections.abc import Iterator

CONSTRUCTS = (
    "atom_carrier", "actor_choice", "bound_multi_arm", "any_arms", "nested_any",
    "helper_action", "initial_choice", "set_binder", "range_binder",
    "generic_impl", "generic_call", "plain_function",
    "int_field", "nat_field", "bool_field", "range_field", "enum_field", "atom_field", "atom_start",
    "stutter_arm", "let_binding",
    "map_atom_key", "map_range_key", "set_field", "seq_field",
    "map_comprehension", "map_update", "update_chain", "set_union", "union_duplicates",
    "set_difference", "set_intersection", "membership", "range_alias", "computed_range",
    "add", "sub", "mul", "extreme_literal", "negation",
    "require", "if_else", "spread", "self_constructor", "record_literal",
    "quant_all", "quant_exists",
    "several_invariants", "constraints", "inductive", "deadlock_false", "deadlock_true",
)


def nodes(x) -> Iterator[tuple[str, dict]]:
    """Every expression node as (kind, payload), depth first."""
    if isinstance(x, dict):
        k = x.get("kind")
        if isinstance(k, dict) and len(k) == 1:
            (name, body), = k.items()
            yield name, body
        for v in x.values():
            yield from nodes(v)
    elif isinstance(x, list):
        for v in x:
            yield from nodes(v)


def type_names(ty) -> Iterator[str]:
    for name, body in nodes(ty):
        if name == "Path" and isinstance(body, list):
            for seg in body[0]["segments"]:
                yield seg["text"]
        if name == "Range":
            yield "<range>"


def _repeats(union: dict) -> bool:
    """A union whose operands, flattened, name the same element or set twice."""
    def operands(x: dict) -> list[str]:
        k = x["kind"]
        if "Binary" in k and k["Binary"]["op"] == "Union":
            return operands(k["Binary"]["lhs"]) + operands(k["Binary"]["rhs"])
        if "Set" in k:
            return [json.dumps(_strip(e)) for e in k["Set"]]
        return [json.dumps(_strip(x))]
    seen = operands({"kind": {"Binary": union}})
    return len(seen) != len(set(seen))


def _strip(x):
    """The node without source spans."""
    if isinstance(x, dict):
        return {k: _strip(v) for k, v in x.items() if k != "span"}
    if isinstance(x, list):
        return [_strip(v) for v in x]
    return x


def constructs(graph: dict, model: str) -> set[str]:
    found: set[str] = set()
    items = graph["files"][0]["ast"]["items"]
    enums, carriers, records = set(), set(), {}
    for item in items:
        if "Type" in item:
            t = item["Type"]
            if t["def"] == "Atoms":
                carriers.add(t["name"]["text"])
            elif isinstance(t["def"], dict) and "Range" in t["def"].get("Alias", {}).get("kind", {}):
                ends = t["def"]["Alias"]["kind"]["Range"]
                literal = all("Int" in ends[e]["kind"] for e in ("lo", "hi"))
                found.add("range_alias" if literal else "computed_range")
            elif "Variants" in t["def"] or isinstance(t["def"], dict):
                enums.add(t["name"]["text"])
        if "Struct" in item:
            records[item["Struct"]["name"]["text"]] = item["Struct"]
        if "Fn" in item:
            found.add("plain_function")
    for item in items:
        if "Impl" in item:
            impl = item["Impl"]
            if impl.get("type_params"):
                found.add("generic_impl")
            for member in impl["items"]:
                name = member.get("name", {}).get("text")
                body = member.get("body")
                anys = sum(1 for n, _ in nodes(body) if n == "Any")
                if name == "init" and anys:
                    found.add("initial_choice")
                    for n, b in nodes(body):
                        if n == "Any" and any(_binds_carrier(x, carriers) for x in b["binders"]):
                            found.add("atom_start")
                elif member.get("kind") == "Action" and name not in ("init", "next") and anys:
                    found.add("helper_action")
        if "Model" in item and item["Model"]["name"]["text"] == model:
            for entry in item["Model"]["entries"]:
                if "Atoms" in entry:
                    found.add("atom_carrier")
                if "Set" in entry:
                    key = entry["Set"]["key"]["text"]
                    value = entry["Set"]["value"]["kind"]
                    if key == "invariants" and len(value.get("Seq", [])) > 1:
                        found.add("several_invariants")
                    if key in ("constraints", "inductive") and value.get("Seq"):
                        found.add(key)
                    if key == "deadlock" and "Bool" in value:
                        found.add(f"deadlock_{str(value['Bool']).lower()}")
    for record in records.values():
        for f in record["fields"]:
            names = list(type_names(f["ty"]))
            head = names[0] if names else ""
            if head == "Int":
                found.add("int_field")
            elif head == "Nat":
                found.add("nat_field")
            elif head == "Bool":
                found.add("bool_field")
            elif head == "<range>":
                found.add("range_field")
            elif head in enums:
                found.add("enum_field")
            elif head in carriers:
                found.add("atom_field")
            elif head == "Map" and len(names) > 1:
                found.add("map_range_key" if names[1] == "<range>" else
                          "map_atom_key" if names[1] in carriers else "map_other_key")
            elif head == "Set":
                found.add("set_field")
            elif head == "Seq":
                found.add("seq_field")
    for name, body in nodes(items):
        if name == "Any":
            binders = body["binders"]
            arms = body["body"].get("Arms") if isinstance(body["body"], dict) else None
            if binders:
                for b in binders:
                    dom = b["domain"]
                    if "In" in dom and "Set" in dom["In"]["kind"]:
                        found.add("set_binder")
                    elif any(n == "Range" for n, _ in nodes(dom)):
                        found.add("range_binder")
                    else:
                        found.add("actor_choice")
                if arms and len(arms) > 1:
                    found.add("bound_multi_arm")
            elif arms and len(arms) > 1:
                found.add("any_arms")
            if any(n == "Any" for n, _ in nodes(body["body"])):
                found.add("nested_any")
            if arms and any(arm.get("kind") == "SelfValue" for arm in arms):
                found.add("stutter_arm")
        elif name == "Quant":
            found.add("quant_" + body["quant"].lower())
        elif name == "GenericPath":
            found.add("generic_call")
        elif name == "MapOf":
            found.add("map_comprehension")
        elif name == "Method" and body["method"]["text"] == "update":
            found.add("map_update")
            if any(n == "Method" and b["method"]["text"] == "update" for n, b in nodes(body["receiver"])):
                found.add("update_chain")
        elif name == "Binary":
            op = body["op"]
            mapping = {"Add": "add", "Sub": "sub", "Mul": "mul", "Union": "set_union", "In": "membership",
                       "Intersect": "set_intersection"}
            if op in mapping:
                found.add(mapping[op])
            if op == "Union" and _repeats(body):
                found.add("union_duplicates")
            if op == "Sub" and "Set" in body["rhs"]["kind"]:
                found.add("set_difference")
        elif name == "Unary" and body["op"] == "Not":
            found.add("negation")
        elif name == "Int" and abs(body) >= 2 ** 62:
            found.add("extreme_literal")
        elif name == "Struct":
            if body.get("base") is not None:
                found.add("spread")
            segs = body["path"]["segments"]
            found.add("self_constructor" if segs[-1]["text"] == "Self" else "record_literal")
        elif name == "If":
            found.add("if_else")
    if any("Require" in stmt for stmt in stmts(items)):
        found.add("require")
    if any("Let" in stmt for stmt in stmts(items)):
        found.add("let_binding")
    return found & set(CONSTRUCTS) | ({"map_other_key"} & found)


def _binds_carrier(binder: dict, carriers: set[str]) -> bool:
    return any(n == "Path" and isinstance(b, list) and b[0]["segments"][-1]["text"] in carriers
               for n, b in nodes(binder["domain"]))


def stmts(x) -> Iterator[dict]:
    if isinstance(x, dict):
        for k, v in x.items():
            if k == "stmts" and isinstance(v, list):
                yield from (s for s in v if isinstance(s, dict))
            yield from stmts(v)
    elif isinstance(x, list):
        for v in x:
            yield from stmts(v)


def table(rows: list[dict]) -> dict:
    """rows: {"constructs": [...], "reached": bool, "origin": "corpus" | "generated"}."""
    out = {}
    for c in CONSTRUCTS:
        present = [r for r in rows if c in r["constructs"]]
        reached = [r for r in present if r["reached"]]
        out[c] = {"present": len(present), "reached": len(reached),
                  "reached_generated": sum(1 for r in reached if r["origin"] == "generated"),
                  "reached_corpus": sum(1 for r in reached if r["origin"] == "corpus")}
    return out
