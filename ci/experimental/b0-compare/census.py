"""All-blockers census producer for the shared fragment census (#606).

Conforms to ci/experimental/census/schema.md (vrai.fragment-census/1):
catalog() and classify(snapshot, identity, files), deterministic, no I/O.

Exact measures: `b0` is the frozen static rule of eligibility.py, unchanged.
Blockers are static syntactic or inventory facts, each decided exactly for the
identity text, but the list is only as complete as the catalog: a construct the
catalog does not name is reported under `other-body-form` or `other-item`.
Opportunities are estimates, each an explicit decision over the stated base.
"""
from __future__ import annotations

import re

import eligibility as e
from census_fairness import STRICT_FAIRNESS_CURRENT

SETTING_BLOCKERS = {
    "properties": "setting-temporal-properties",
    "step_properties": "setting-step-properties",
    "refines": "setting-refinement",
    "assumptions": "setting-assumptions",
    "fairness": "setting-fairness",
    "symmetry": "setting-symmetry",
    "constraints": "setting-constraints",
    "step_constraints": "setting-step-constraints",
    "terminal": "setting-terminal",
    "inductive": "setting-inductive",
    "rankings": "setting-rankings",
    "hidden": "setting-hidden",
    "log": "setting-log",
    "spec": "setting-spec",
    "expect": "setting-expect",
}
# Settings that carry no checking semantics the B0 rule would have to support.
HARMLESS_SETTINGS = {"expect"}

SEMANTIC = {
    "multi-file-or-based": "Import graph is not the entry alone, or the model has a base chain",
    "unparsed-file": "A graph file does not tokenize or parse at item level",
    "model-header-not-plain": "No parsed file declares an unbased model with the selected name, or the identity has a base chain",
    "item-type": "Extra type item",
    "item-enum": "Extra enum item",
    "item-trait": "Extra trait item",
    "item-use": "Extra use item",
    "item-const-used": "Extra const item that the file refers to elsewhere",
    "item-free-fn": "Extra free fn item",
    "item-spec": "Extra spec item",
    "item-other": "Extra item of another kind, or record or impl shape outside B0",
    "field-int": "Record field of Int or Nat type",
    "field-enum-or-named": "Record field of a named (enum or record) type",
    "field-set": "Record field of Set type",
    "field-map": "Record field of Map type",
    "field-seq": "Record field of Seq type",
    "field-option": "Record field of Option type",
    "field-other": "Record field of another type",
    "setting-deadlock-checking": "deadlock setting absent or not false",
    "fairness-strict-admission": "Blocked by fairness at strict admission per the external 104-identity inventory (explicit fairness setting or fairness derived from the model); current snapshot only",
    "setting-extra-settings": "model sets something besides init, next, invariants, deadlock",
    "setting-invariants-shape": "invariants setting is an explicit empty list or has an entry that is not Record::member",
    "setting-invariants-absent": "model has no invariants setting",
    "setting-constants": "model binds constants or domains (Const, Atoms or Type entries)",
    "setting-no-model-entries": "inventory has no init or next setting",
    "body-quantifier": "A body uses a quantifier (all, any, exists, choose, for)",
    "body-collection-op": "A body builds or queries a collection (Set, Map, Seq, method call, index)",
    "body-arithmetic-or-compare": "A body uses arithmetic or comparison operators",
    "body-control": "A body uses if, match, let or require",
    "body-disjunction-or-implication": "A body uses || or =>",
    "body-parameterized": "A member takes parameters or an action takes an argument",
    "other-body-form": "A body fails the Reads rule for a reason the catalog does not name",
}
HARMLESS = {
    "item-const-unused": "Extra const item that nothing in the file refers to",
    "item-type-unused": "Extra type item that nothing in the file refers to",
    "setting-expect": "expect setting, which records an expected verdict and adds no check",
    "record-derive": "derive attribute on the record",
}
BLOCKERS = {**SEMANTIC, **HARMLESS, **{v: f"{k} setting present" for k, v in SETTING_BLOCKERS.items() if k not in HARMLESS_SETTINGS}}
# The shared model name used above is also the semantic one for fairness.
OPPORTUNITIES = {
    "b0-minus-harmless": "Estimated: identities whose only blockers are harmless declarations (HARMLESS set)",
    "b0-plus-int-fields": "Estimated: only blockers are int fields plus harmless ones; needs Int fields and arithmetic support",
    "b0-plus-enum-fields": "Estimated: only blockers are named-type fields plus harmless ones; needs finite enums",
    "b0-plus-deadlock": "Estimated: only blockers are deadlock checking plus harmless ones",
    "b0-plus-fairness": "Estimated: only blockers are fairness plus harmless ones",
    "b0-plus-quantification": "Estimated: only blockers are quantifier bodies plus harmless ones",
    "b1-language-surface": "Estimated: blockers all lie in the data and expression surface (fields, enums, constants, bodies, declarations, deadlock), with no assumptions, fairness, temporal, refinement, step, symmetry, inductive or other checking setting",
}
OPPORTUNITY_SETS = {
    "b0-minus-harmless": set(),
    "b0-plus-int-fields": {"field-int"},
    "b0-plus-enum-fields": {"field-enum-or-named"},
    "b0-plus-deadlock": {"setting-deadlock-checking"},
    "b0-plus-fairness": {"setting-fairness", "fairness-strict-admission"},
    "b0-plus-quantification": {"body-quantifier"},
    "b1-language-surface": {
        "field-int", "field-enum-or-named", "field-set", "field-map", "field-seq", "field-option", "field-other",
        "setting-deadlock-checking", "setting-constants", "item-type", "item-enum", "item-const-used", "item-free-fn",
        "body-quantifier", "body-collection-op", "body-arithmetic-or-compare", "body-control",
        "body-disjunction-or-implication", "body-parameterized"},
}


def catalog() -> dict:
    return {
        "exact": {"b0": "Eligible under the frozen static B0 rule (eligibility.py, rule.md)"},
        "opportunities": dict(OPPORTUNITIES),
        "blockers": dict(sorted(BLOCKERS.items())),
        "limitations": [
            "Blockers are static facts about syntax and the #586 inventory; they say nothing about resource use or about the installed route.",
            "Blocker completeness is relative to this catalog. Unnamed constructs appear as other-body-form or item-other.",
            "An opportunity is true when every blocker present lies in its extension set plus harmless; this does not imply the extension is implementable, only an upper bound under that assumption.",
            "fairness-strict-admission is external engine-derived data for the current snapshot only; setting-fairness is the static inventory setting. The pinned snapshot has no strict-admission data, so its fairness blocker is the setting alone and may undercount.",
            "Body scans are token based and run over the whole graph, so a blocker in an unused member is still reported.",
        ],
    }


MEMBER_REF = re.compile(r"[A-Za-z_][A-Za-z0-9_]*::[A-Za-z_][A-Za-z0-9_]*")
ITEM_STARTS = e.ITEM_KEYWORDS | {"effect", "test"}


def parse_items(toks: list[str]) -> list[e.Item]:
    """Tolerant item scan: a head runs to the first top-level brace or semicolon, and
    stray tokens up to the next item start are folded into the preceding item."""
    c, out = e.Cursor(toks), []
    while c.peek() is not None:
        derived = False
        while c.peek() == "#":
            c.next()
            attr = c.group("[", "]")
            derived |= bool(attr) and attr[0] == "derive"
        if c.peek() == "pub":
            c.next()
        kind = c.next()
        if kind not in ITEM_STARTS:
            out.append(e.Item("other", [kind], None))
            continue
        head = []
        while c.peek() not in ("{", ";", None):
            if c.peek() in ("(", "["):
                close = ")" if c.peek() == "(" else "]"
                head.append(c.peek())
                head += c.group(c.peek(), close)
                head.append(close)
            else:
                head.append(c.next())
        body = None
        if c.peek() == "{":
            body = c.group("{", "}")
        elif c.peek() == ";":
            c.next()
        out.append(e.Item(kind, head + (["#derive"] if derived else []), body))
    return out


def _body_blockers(tokens: list[str]) -> set[str]:
    out: set[str] = set()
    toks = set(tokens)
    if toks & {"all", "any", "exists", "choose", "for"}:
        out.add("body-quantifier")
    if toks & {"Set", "Map", "Seq", "[", "in", "len", "contains", "insert", "push", "remove", "get", "keys", "values"}:
        out.add("body-collection-op")
    if toks & {"+", "-", "*", "/", "%", "<", ">", "<=", ">=", "==", "!="}:
        out.add("body-arithmetic-or-compare")
    if toks & {"if", "match", "let", "require", "else"}:
        out.add("body-control")
    if toks & {"||", "=>"}:
        out.add("body-disjunction-or-implication")
    return out


def _field_blockers(ty: list[str]) -> str:
    head = ty[0] if ty else ""
    if head in ("Int", "Nat"):
        return "field-int"
    return {"Set": "field-set", "Map": "field-map", "Seq": "field-seq", "Option": "field-option"}.get(
        head, "field-enum-or-named" if re.fullmatch(r"[A-Z][A-Za-z0-9_]*", head) else "field-other")


def classify(snapshot: str, identity: dict, files: dict[str, bytes]) -> dict:
    entry, model = identity["entry"], identity["model"]
    graph = identity["graph"]
    blockers: set[str] = set()
    plain_header, unparsed = False, False
    source = files.get(entry, b"")
    ok, _, _ = e.eligibility(entry, graph, identity["base_chain"], model, source)
    if len(graph) != 1 or identity["base_chain"]:
        blockers.add("multi-file-or-based")
    # inventory.py names a Spec entry "spec" and a Refines entry "refines"; both are model settings here.
    names = {s["name"] for s in identity["settings"] if s["entry"] in ("Set", "Spec", "Refines")}
    for k, v in SETTING_BLOCKERS.items():
        if k in names:
            blockers.add(v if k not in HARMLESS_SETTINGS else "setting-expect")
    if "init" not in names or "next" not in names:
        blockers.add("setting-no-model-entries")
    if any(s["entry"] in ("Const", "Atoms", "Type") for s in identity["settings"]):
        blockers.add("setting-constants")
    for s in identity["settings"]:
        if s["entry"] == "Set" and s["name"] == "deadlock" and s["items"] != ["false"]:
            blockers.add("setting-deadlock-checking")
    if "deadlock" not in names:
        blockers.add("setting-deadlock-checking")
    invariants = [s for s in identity["settings"] if s["entry"] == "Set" and s["name"] == "invariants"]
    if not invariants:
        blockers.add("setting-invariants-absent")
    if any(not s["items"] or not all(MEMBER_REF.fullmatch(i) for i in s["items"]) for s in invariants):
        blockers.add("setting-invariants-shape")
    if identity["base_chain"]:
        blockers.add("model-header-not-plain")
    if names - {"init", "next", "invariants", "deadlock"} - set(SETTING_BLOCKERS):
        blockers.add("setting-extra-settings")
    if snapshot == "current" and (entry, model, identity.get("source_sha256")) in STRICT_FAIRNESS_CURRENT:
        blockers.add("fairness-strict-admission")
    for path, data in sorted(files.items()):
        try:
            toks = e.tokens(data.decode("utf-8"))
            its = parse_items(toks)
        except (e.Refuse, UnicodeDecodeError):
            blockers.add("unparsed-file")
            unparsed = True
            continue
        plain_header |= any(it.kind == "model" and it.head == [model] for it in its)
        flat = [t for it in its for t in (it.body or [])]
        for it in its:
            body_text = " ".join(it.body or [])
            others = " ".join(t for o in its if o is not it for t in (o.head + (o.body or [])))
            if it.kind == "struct" and path == entry:
                if "#derive" in it.head:
                    blockers.add("record-derive")
                for part in e.split_top(it.body or [], ","):
                    if len(part) >= 3 and part[1] == ":":
                        ty = part[2:]
                        if ty != ["Bool"]:
                            blockers.add(_field_blockers(ty))
            elif it.kind in ("impl", "model", "struct"):
                pass
            else:
                name = next((t for t in it.head if e.ident(t) and t not in e.ITEM_KEYWORDS), "")
                used = bool(name) and name in (others + " " + body_text).split() and \
                    re.search(rf"\b{re.escape(name)}\b", others) is not None
                if it.kind == "const":
                    blockers.add("item-const-used" if used else "item-const-unused")
                elif it.kind == "type":
                    blockers.add("item-type" if used else "item-type-unused")
                elif it.kind == "enum":
                    blockers.add("item-enum")
                elif it.kind in ("trait", "use", "spec"):
                    blockers.add("item-" + it.kind)
                elif it.kind == "fn":
                    blockers.add("item-free-fn")
                else:
                    blockers.add("item-other")
        if path == entry:
            impls = [it for it in its if it.kind == "impl"]
            try:
                for im in impls:
                    for m in e.methods(im.body or []):
                        if m.params or m.generic:
                            blockers.add("body-parameterized")
                        blockers |= _body_blockers(m.body)
            except e.Refuse:
                blockers.add("item-other")
        else:
            blockers |= _body_blockers(flat)
    if not plain_header and not unparsed:
        blockers.add("model-header-not-plain")
    if not ok and not blockers:
        blockers.add("other-body-form")
    present = blockers - set(HARMLESS)
    opps = {}
    for name, ext in OPPORTUNITY_SETS.items():
        opps[name] = True if ok else (present <= ext and not (blockers - set(HARMLESS) - ext))
    return {"exact": {"b0": ok}, "opportunities": opps, "blockers": sorted(blockers)}
