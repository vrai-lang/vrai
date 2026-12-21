"""Static B0 eligibility for the #605 corpus comparison.

The rule reads only the inventory (graph shape) and the bytes of the entry
file. It never runs a checker, a classifier or a verifier, and it never reads
a recorded verdict. It mirrors the source clauses of the frozen B0 fragment
(B0Source.declarations, body, assignments, B0Expressions) at the pinned B0
candidate. Resource limits, span-key collisions and packet depth are not part
of the rule: they are decided by the installed route at run time and reported
there. Where the text is ambiguous the rule admits (superset), so
over-inclusion surfaces in the run and under-inclusion cannot hide.
"""
from __future__ import annotations

from dataclasses import dataclass
from hashlib import sha256
import json
import re
import subprocess
import sys
from pathlib import Path

KEYWORDS = {"action", "all", "any", "as", "choose", "const", "else", "exists", "false", "fn",
            "for", "if", "impl", "in", "let", "match", "model", "require", "self", "spec",
            "struct", "trait", "true", "type", "use"}
RESERVED_RECORD = {"Self", "Bool", "Int", "Nat", "Map", "Set", "Seq", "Option"}
ITEM_KEYWORDS = {"struct", "impl", "model", "type", "spec", "enum", "trait", "fn", "use",
                 "const", "action", "static", "mod"}
TOKEN = re.compile(r"""
    (?P<ws>\s+)|(?P<line>//[^\n]*)|(?P<block>/\*.*?\*/)
  | (?P<str>"(?:\\.|[^"\\])*")|(?P<chr>'(?:\\.|[^'\\])')
  | (?P<id>[A-Za-z_][A-Za-z0-9_]*)|(?P<num>[0-9][0-9_]*)
  | (?P<op>::|->|=>|&&|\|\||==|!=|<=|>=|\.\.=|\.\.|[{}()\[\];,:.!<>=&|+\-*/%#@?^~$'])
""", re.X | re.S)


class Refuse(Exception):
    def __init__(self, clause: str, detail: str = "") -> None:
        super().__init__(clause)
        self.clause, self.detail = clause, detail


def tokens(text: str) -> list[str]:
    out, i = [], 0
    while i < len(text):
        m = TOKEN.match(text, i)
        if not m:
            raise Refuse("G0-lex", text[i:i + 12])
        i = m.end()
        if m.lastgroup not in ("ws", "line", "block"):
            out.append(m.group())
    return out


def ident(name: str) -> bool:
    return bool(re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", name)) and name != "_" and name not in KEYWORDS


class Cursor:
    def __init__(self, toks: list[str]) -> None:
        self.t, self.i = toks, 0

    def peek(self, k: int = 0) -> str | None:
        return self.t[self.i + k] if self.i + k < len(self.t) else None

    def next(self) -> str:
        if self.i >= len(self.t):
            raise Refuse("G0-eof")
        self.i += 1
        return self.t[self.i - 1]

    def take(self, want: str, clause: str) -> None:
        if self.peek() != want:
            raise Refuse(clause, f"expected {want!r}, found {self.peek()!r}")
        self.i += 1

    def group(self, open_: str, close: str) -> list[str]:
        """Consume a balanced group and return the tokens strictly inside."""
        self.take(open_, "G0-group")
        depth, start = 1, self.i
        while depth:
            t = self.next()
            depth += (t == open_) - (t == close)
        return self.t[start:self.i - 1]


@dataclass
class Item:
    kind: str
    head: list[str]
    body: list[str] | None


def items(toks: list[str]) -> list[Item]:
    c, out = Cursor(toks), []
    while c.peek() is not None:
        derived = False
        while c.peek() == "#":
            c.next()
            attr = c.group("[", "]")
            derived |= bool(attr) and attr[0] == "derive"
        if c.peek() == "pub":
            c.next()
        kind = c.next()
        if kind not in ITEM_KEYWORDS:
            raise Refuse("G2-items", f"unrecognized item start {kind!r}")
        head = []
        while c.peek() not in ("{", ";", None):
            head.append(c.next())
        if c.peek() == "{":
            out.append(Item(kind, head + (["#derive"] if derived else []), c.group("{", "}")))
        else:
            c.take(";", "G2-items")
            out.append(Item(kind, head, None))
    return out


def split_top(toks: list[str], sep: str) -> list[list[str]]:
    parts, cur, depth = [], [], 0
    for t in toks:
        depth += t in "([{" and len(t) == 1
        depth -= t in ")]}" and len(t) == 1
        if t == sep and depth == 0:
            parts.append(cur)
            cur = []
        else:
            cur.append(t)
    if cur:
        parts.append(cur)
    return parts


@dataclass
class Method:
    kind: str
    name: str
    receiver: str  # "none" | "value" | "other"
    params: int
    generic: bool
    spec: bool
    ret: list[str]
    body: list[str]


def methods(toks: list[str]) -> list[Method]:
    c, out = Cursor(toks), []
    while c.peek() is not None:
        spec = False
        while c.peek() in ("#", "pub", "spec"):
            if c.peek() == "#":
                c.next()
                c.group("[", "]")
            else:
                spec |= c.next() == "spec"
        kind = c.next()
        if kind not in ("fn", "action"):
            raise Refuse("G5-members", f"member {kind!r}")
        name = c.next()
        generic = c.peek() == "<"
        if generic:
            raise Refuse("G7-signature", f"{name}: type parameters")
        params = split_top(c.group("(", ")"), ",")
        receiver = "none"
        if params and params[0] == ["self"]:
            receiver = "value"
            params = params[1:]
        elif params and "self" in params[0]:
            receiver = "other"
        c.take("->", "G7-signature")
        ret = []
        while c.peek() != "{":
            if c.peek() is None:
                raise Refuse("G7-signature", f"{name}: no body")
            ret.append(c.next())
        out.append(Method(kind, name, receiver, len(params), generic, spec, ret, c.group("{", "}")))
    return out


def expr(toks: list[str], fields: list[str]) -> None:
    """Reads: Boolean literals, self.field, negation, conjunction, parentheses."""
    c = Cursor(toks)

    def unary() -> None:
        t = c.peek()
        if t == "!":
            c.next()
            unary()
        elif t == "(":
            inner = c.group("(", ")")
            expr(inner, fields)
        elif t in ("true", "false"):
            c.next()
        elif t == "self":
            c.next()
            c.take(".", "G9-expression")
            f = c.next()
            if f not in fields:
                raise Refuse("G9-unknown-field", f)
        else:
            raise Refuse("G9-expression", f"unsupported {t!r}")

    unary()
    while c.peek() == "&&":
        c.next()
        unary()
    if c.peek() is not None:
        raise Refuse("G9-expression", f"unsupported {c.peek()!r}")


def record_literal(body: list[str], record: str, fields: list[str], literal_only: bool) -> None:
    c = Cursor(body)
    if c.next() not in (record, "Self"):
        raise Refuse("G8-assignment", "tail is not the record")
    inner = c.group("{", "}")
    if c.peek() is not None:
        raise Refuse("G8-assignment", "trailing tokens")
    seen: list[str] = []
    for part in split_top(inner, ","):
        if not part or part[0] == "..":
            raise Refuse("G8-assignment", "spread or empty entry")
        if len(part) < 3 or part[1] != ":":
            raise Refuse("G8-assignment", "shorthand or malformed entry")
        key, value = part[0], part[2:]
        if key in seen:
            raise Refuse("G8-assignment", f"duplicate {key}")
        if key not in fields:
            raise Refuse("G8-unknown-field", key)
        seen.append(key)
        if literal_only:
            if value not in (["true"], ["false"]):
                raise Refuse("G8-init-literal", f"{key}")
        else:
            expr(value, fields)
    if set(seen) != set(fields):
        raise Refuse("G8-missing-field", ",".join(sorted(set(fields) - set(seen))))


def refs(toks: list[str], record: str, clause: str) -> list[str]:
    if len(toks) != 3 or toks[0] != record or toks[1] != "::" or not ident(toks[2]):
        raise Refuse(clause, "reference is not Record::member")
    return [toks[2]]


def decide(entry_tokens: list[str], model: str) -> None:
    """Raise Refuse with the first failed clause, or return when eligible."""
    its = items(entry_tokens)
    if len(its) != 3:
        raise Refuse("G2-items", f"{len(its)} top-level items, need exactly 3")
    kinds = sorted(i.kind for i in its)
    if kinds != ["impl", "model", "struct"]:
        raise Refuse("G2-items", "items are " + ",".join(kinds) + ", need one model, one record, one impl")
    st = next(i for i in its if i.kind == "struct")
    im = next(i for i in its if i.kind == "impl")
    mo = next(i for i in its if i.kind == "model")
    if mo.head != [model]:
        raise Refuse("G3-model-header", "model is based, anonymous or not the selected name")
    if len(st.head) != 1 or "#derive" in st.head:
        raise Refuse("G4-record", "generics, derive or malformed record header")
    record = st.head[0]
    if not ident(record) or not ident(model) or record == model or record in RESERVED_RECORD:
        raise Refuse("G3-names", f"record {record!r} or model {model!r}")
    cols = split_top(st.body or [], ",")
    if not cols:
        raise Refuse("G4-record", "no fields")
    fields = []
    for part in cols:
        if len(part) != 3 or part[1] != ":" or not ident(part[0]):
            raise Refuse("G4-record", "malformed field")
        if part[0] in fields:
            raise Refuse("G4-record", f"duplicate field {part[0]}")
        if part[2] != "Bool":
            raise Refuse("G4-field-type", f"{part[0]}: {part[2]}")
        fields.append(part[0])
    if im.head != [record]:
        raise Refuse("G5-impl", "not an inherent impl of the record")
    ms = methods(im.body or [])
    names = [m.name for m in ms]
    if any(not ident(n) for n in names) or len(set(names)) != len(names):
        raise Refuse("G5-members", "invalid or duplicate method name")
    entries = split_top(mo.body or [], ";")
    if [e[0] if e else None for e in entries] != ["init", "next", "invariants", "deadlock"] or \
            any(len(e) < 3 or e[1] != "=" for e in entries):
        raise Refuse("G6-settings", "model must set exactly init, next, invariants, deadlock in order")
    init = refs(entries[0][2:], record, "G6-reference")[0]
    step = refs(entries[1][2:], record, "G6-reference")[0]
    if init == step:
        raise Refuse("G6-reference", "init and next are the same member")
    inv = entries[2][2:]
    if not (len(inv) >= 3 and inv[0] == "[" and inv[-1] == "]"):
        raise Refuse("G6-invariants", "invariants is not a sequence")
    invariants = split_top(inv[1:-1], ",")
    if not invariants:
        raise Refuse("G6-invariants", "empty invariant sequence")
    for r in invariants:
        refs(r, record, "G6-reference")
    if entries[3][2:] != ["false"]:
        raise Refuse("G6-deadlock", "deadlock is not explicitly false")
    by = {m.name: m for m in ms}
    for want, role, recv, literal in ((init, "init", "none", True), (step, "next", "value", False)):
        m = by.get(want)
        if m is None:
            raise Refuse("G6-missing-method", want)
        if m.kind != "action" or m.receiver != recv or m.spec or m.params or m.ret != [record]:
            raise Refuse("G7-signature", f"{role} {want}")
        record_literal(m.body, record, fields, literal)
    others = [m for m in ms if m.name not in (init, step)]
    for m in others:
        if m.name in ("Some", "None"):
            raise Refuse("G3-names", f"predicate {m.name}")
        if m.kind != "fn" or m.receiver != "value" or m.spec or m.params or m.ret != ["Bool"]:
            raise Refuse("G7-signature", f"method {m.name}")
        expr(m.body, fields)
    for r in invariants:
        if r[2] not in {m.name for m in others}:
            raise Refuse("G6-missing-method", r[2])


def eligibility(entry: str, graph: list[dict], base_chain: list, model: str, source: bytes) -> tuple[bool, str, str]:
    """Return (eligible, clause, detail). The clause is empty when eligible."""
    try:
        if not entry or len(graph) != 1 or graph[0]["path"] != entry or graph[0]["imports"]:
            raise Refuse("G1-graph", "entry is not the whole import graph")
        if base_chain:
            raise Refuse("G1-graph", "model has a base chain")
        decide(tokens(source.decode("utf-8")), model)
    except Refuse as r:
        return False, r.clause, r.detail
    except UnicodeDecodeError:
        return False, "G0-lex", "not UTF-8"
    return True, "", ""


SNAPSHOTS = ("current", "pinned")


def git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=root)


def survey(root: Path, snapshot_ref: str = "origin/main") -> dict:
    rows = []
    for name in SNAPSHOTS:
        snap = json.loads(git(root, "show", f"{snapshot_ref}:ci/baseline/snapshots/{name}.json"))
        for ident_ in snap["identities"]:
            entry = ident_["entry"]
            src = git(root, "show", f"{snap['revision']}:spock/{entry}")
            for f in ident_["graph"]:
                if f["path"] == entry and sha256(src).hexdigest() != f["sha256"]:
                    raise SystemExit(f"entry digest differs from the inventory: {name} {entry}")
            ok, clause, detail = eligibility(entry, ident_["graph"], ident_["base_chain"], ident_["model"], src)
            rows.append(dict(snapshot=name, revision=snap["revision"], entry=entry, model=ident_["model"],
                             source_sha256=ident_["source_sha256"], eligible=ok, first_failed_clause=clause,
                             detail=detail))
    return dict(schema="b0-corpus-eligibility/1", rule="rule.md", identities=rows)


def canonical(doc: dict) -> bytes:
    return (json.dumps(doc, sort_keys=True, indent=1, ensure_ascii=True) + "\n").encode()


if __name__ == "__main__":
    here = Path(__file__).resolve().parent
    root = Path(subprocess.check_output(["git", "rev-parse", "--show-toplevel"], cwd=here, text=True).strip())
    doc = survey(root, sys.argv[1] if len(sys.argv) > 1 else "origin/main")
    sys.stdout.buffer.write(canonical(doc))
