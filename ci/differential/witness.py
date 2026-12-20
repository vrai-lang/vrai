"""Independent validation of an alternate Rust witness.

When Rust and F0029 both find a program unsafe but report different first failures, the
certified F0029 failure stands (its diagnosis order is the deterministic one) and Rust's
witness is an alternate. It is accepted only when F0029 itself certifies it, on a derived
program that keeps the original transitions along the witness and cannot report another
failure first:

* the original `next` gains `require self.witness_before()`, and `witness_next` chooses it
  or a stutter guarded by the negation, so only witness states before the last one expand
  (F0029 refuses an `if` around the call, but takes the `require`);
* `invariants` is the violated predicate alone, `inductive` goes and `deadlock` is false.
  State constraints stay as they are, as the final entry. Other models are dropped.

F0029 must then certify a violation of the same predicate along a trace equal to Rust's,
state by state. A shallower violation at a stuttering state off the witness gives another
trace, and the witness stays unvalidated. A state is described by field conditions. A value
that cannot be written without naming an atom (atom-valued fields, nonempty sets, maps
keyed by atoms with differing values, nonempty sequences) makes the witness unrenderable,
and the cell keeps its disagreement.
"""

from __future__ import annotations

import re


class Unrenderable(Exception):
    """A witness state this module cannot describe in source."""


def owner_and_member(graph: dict, model: str, key: str) -> tuple[str, str]:
    for item in graph["files"][0]["ast"]["items"]:
        body = item.get("Model")
        if body and body["name"]["text"] == model:
            for entry in body["entries"]:
                s = entry.get("Set")
                if s and s["key"]["text"] == key:
                    segs = s["value"]["kind"].get("Path", {}).get("segments", [])
                    if len(segs) == 2:
                        return segs[0]["text"], segs[1]["text"]
    raise Unrenderable(f"no qualified {key}")


def field_types(graph: dict, owner: str) -> dict[str, tuple[str, list]]:
    """Field name to (outer type name, type arguments) of the state struct."""
    for item in graph["files"][0]["ast"]["items"]:
        st = item.get("Struct")
        if st and st["name"]["text"] == owner:
            out = {}
            for f in st["fields"]:
                kind = f["ty"]["kind"]
                if "Path" in kind:
                    path, args = kind["Path"]
                    out[f["name"]["text"]] = (path["segments"][-1]["text"], args)
                else:
                    out[f["name"]["text"]] = (next(iter(kind)), [])
            return out
    raise Unrenderable(f"no struct {owner}")


def type_name(ty: dict) -> str:
    kind = ty["kind"]
    if "Path" in kind:
        return kind["Path"][0]["segments"][-1]["text"]
    return next(iter(kind))


def scalar(value, atoms: set[str]) -> str:
    if isinstance(value, bool):
        return "true" if value else "false"
    if isinstance(value, int):
        return str(value) if value >= 0 else f"(0 - {-value - 1} - 1)"
    if isinstance(value, str) and value not in atoms and re.fullmatch(r"[A-Za-z_]\w*", value):
        return value
    raise Unrenderable(f"value {value!r}")


def conditions(state: dict, types: dict[str, tuple[str, list]], atoms: set[str],
               atom_types: set[str]) -> list[str]:
    out = []
    for name, value in state.items():
        outer, args = types[name]
        here = f"self.{name}"
        if outer == "Map":
            key_type = type_name(args[0])
            if key_type in atom_types:
                values = {repr(v) for _, v in value}
                if len(values) != 1:
                    raise Unrenderable("atom-keyed map with differing values")
                out.append(f"all q: {key_type} {{ {here}[q] == {scalar(value[0][1], atoms)} }}")
            else:
                out.extend(f"{here}[{scalar(k, atoms)}] == {scalar(v, atoms)}" for k, v in value)
        elif outer == "Set":
            element = type_name(args[0])
            if value:
                raise Unrenderable("nonempty set")
            out.append(f"!(exists q: {element} {{ q in {here} }})")
        elif outer == "Seq":
            if value:
                raise Unrenderable("nonempty sequence")
            out.append(f"{here}.len() == 0")
        elif isinstance(value, (list, dict)):
            raise Unrenderable(f"field {name}")
        else:
            out.append(f"{here} == {scalar(value, atoms)}")
    return out or ["true"]


MODEL_LINE = re.compile(r"\s*(type\s+\w+\s*=.*|const\s+.*|\w+\s*=.*);\s*")


def derive(source: str, graph: dict, model: str, prop: str, trace: list[dict],
           atoms: set[str]) -> str:
    """The derived program, or Unrenderable."""
    owner, step = owner_and_member(graph, model, "next")
    types = field_types(graph, owner)
    atom_types = {item["Type"]["name"]["text"] for item in graph["files"][0]["ast"]["items"]
                  if "Type" in item and item["Type"]["def"] == "Atoms"}
    states = ["(" + " && ".join(conditions(s, types, atoms, atom_types)) + ")" for s in trace]
    if not prop.startswith(f"{owner}::"):
        raise Unrenderable("predicate of another owner")
    before = " || ".join(states[:-1]) or "false"
    members = (f"    fn witness_before(self) -> Bool {{ {before} }}\n"
               f"    action witness_stay(self) -> {owner} {{\n        require !self.witness_before();\n"
               f"        self\n    }}\n"
               f"    action witness_next(self) -> {owner} {{ any {{ self.{step}(), self.witness_stay() }} }}\n")
    impl = re.search(rf"^impl {re.escape(owner)} \{{\n", source, re.M)
    if impl is None:
        raise Unrenderable("no plain impl block")
    text = source[:impl.end()] + members + source[impl.end():]
    # Guard the original step: F0029 refuses an `if` around a call, but takes a `require`.
    guard = "require self.witness_before();"
    head = rf"^(    action {re.escape(step)}\(self\) -> (?:{re.escape(owner)}|Self) \{{)"
    one_line = re.compile(head + r" (.*) \}$", re.M)
    if one_line.search(text):
        text = one_line.sub(lambda m: f"{m[1]}\n        {guard}\n        {m[2]}\n    }}", text, count=1)
    else:
        opening = re.compile(head + r"\n", re.M)
        if not opening.search(text):
            raise Unrenderable(f"no action {step}")
        text = opening.sub(lambda m: f"{m[1]}\n        {guard}\n", text, count=1)
    block = re.search(rf"^model {re.escape(model)} \{{\n(.*?)^\}}", text, re.M | re.S)
    if block is None:
        raise Unrenderable("no model block")
    kept, constraints = [], None
    for line in block.group(1).splitlines():
        if not line.strip() or line.strip().startswith("//"):
            continue
        if not MODEL_LINE.fullmatch(line):
            raise Unrenderable(f"model line {line.strip()!r}")
        key = line.strip().split("=", 1)[0].split()[-1] if "=" in line else ""
        if key == "constraints":
            constraints = line
        elif key not in ("next", "invariants", "inductive", "deadlock"):
            kept.append(line)
    body = "\n".join(kept + [f"    next = {owner}::witness_next;",
                             f"    invariants = [{prop}];",
                             "    deadlock = false;"]
                     + ([constraints] if constraints else [])) + "\n"
    # Other models of the file are dropped: the derived program checks one selection.
    text = text[:block.start(1)] + body + text[block.end(1):]
    others = re.compile(rf"^model (?!{re.escape(model)} \{{)\w+ \{{\n.*?^\}}\n?", re.M | re.S)
    return others.sub("", text)
