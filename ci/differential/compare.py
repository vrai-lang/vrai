"""Classify the three normalized outcomes of one (program, model) into cells.

A cell is one pair of checkers on one input. Its class is one of

  agree            both decided, and every compared field is equal
  disagree:FIELD   both decided and FIELD differs; FIELD in
                   verdict      safe against a failing state
                   failure      the kind of failing state (violation, range, fault, deadlock)
                   property     the violated invariant
                   trace_length the number of states of the counterexample
                   distinct     distinct states of a complete safe search
                   generated, depth   (rust against production only)
  accepts_rejected one side decided a model the other rejects at load: a frontend difference
  refused          a side is unsupported, inconclusive or unknown (counted, never agreement)
  both_rejected    both reject the input (counted, never agreement)
  witness_order    a different first failure (kind or invariant), where F0029's certified one
                   stands and Rust's alternate witness was certified by F0029 on a derived
                   program (witness.py); counted, never agreement and never a disagreement
  out_of_scope     Rust reports a violated `inductive` strengthening and production, whose
                   `SafeC` lists `inductive` as ignored, reports safe (counted, never agreement)
  protocol         a side erred, failed its own evidence check or broke its output contract

`notes` hold differences that are not disagreements: two counterexamples of equal length that
visit different states (either checker may pick any shortest path), and traces whose values
this differential cannot relate.
"""
from __future__ import annotations

from backends import DECIDED, UNSAFE, canonical_trace

PAIRS = (("rust", "f0029"), ("rust", "production"), ("production", "f0029"))
REFUSED = ("unsupported", "inconclusive", "unknown")
PROTOCOL = ("error", "evidence_failure")


def coarse(status: str) -> str:
    return "unsafe" if status in UNSAFE else status


def cell(a: dict, b: dict, atoms: dict[str, int]) -> dict:
    sa, sb = a["status"], b["status"]
    if sa in PROTOCOL or sb in PROTOCOL:
        return {"class": "protocol"}
    if sa == "rejected" and sb == "rejected":
        return {"class": "both_rejected"}
    if sa in REFUSED or sb in REFUSED:
        return {"class": "refused"}
    if "rejected" in (sa, sb):
        return {"class": "accepts_rejected"}
    assert sa in DECIDED and sb in DECIDED, (sa, sb)
    for x, y in ((a, b), (b, a)):
        if x.get("inductive") and y["backend"] == "production" and y["status"] == "safe" \
                and "inductive" in y.get("ignored", []):
            return {"class": "out_of_scope", "notes": ["inductive strengthening ignored by SafeC"]}
    if coarse(sa) != coarse(sb):
        return {"class": "disagree:verdict"}
    notes = []
    first = None
    if "unsafe" not in (sa, sb) and sa != sb:
        lengths = [len(x["trace"]) if x.get("trace") is not None else None for x in (a, b)]
        first = {"class": "disagree:failure", "kinds": [sa, sb], "lengths": lengths}
    elif sa == sb == "violation" and a.get("property") != b.get("property"):
        first = {"class": "disagree:property", "values": [a.get("property"), b.get("property")]}
    if first is not None:
        if any(x["backend"] == "rust" and x.get("witness") == "validated" for x in (a, b)) \
                and {a["backend"], b["backend"]} == {"rust", "f0029"}:
            return {"class": "witness_order", "notes": [f"{first['class']}; Rust witness certified by F0029"]}
        return first
    ta, tb = a.get("trace"), b.get("trace")
    if ta is not None and tb is not None:
        if len(ta) != len(tb):
            return {"class": "disagree:trace_length", "values": [len(ta), len(tb)]}
        ca, cb = canonical_trace(a, atoms), canonical_trace(b, atoms)
        if ca is None or cb is None:
            notes.append("trace values not related")
        elif ca != cb:
            notes.append("trace values differ at equal length")
        else:
            notes.append("trace values equal")
    if sa == "safe" == sb:
        fields = ["distinct"]
        if {a["backend"], b["backend"]} == {"rust", "production"}:
            fields += ["generated", "depth"]
        if a.get("unchecked") or b.get("unchecked"):
            notes.append("rust left properties unchecked")
            fields = []
        for field in fields:
            if field in a and field in b and a[field] != b[field]:
                return {"class": f"disagree:{field}", "values": [a[field], b[field]]}
    return {"class": "agree", "notes": notes}


def classify(outcomes: dict[str, dict], atoms: dict[str, int]) -> dict[str, dict]:
    return {f"{x}~{y}": cell(outcomes[x], outcomes[y], atoms)
            for x, y in PAIRS if x in outcomes and y in outcomes}


def disagreements(cells: dict[str, dict]) -> list[str]:
    return [f"{pair} {c['class']}" for pair, c in cells.items()
            if c["class"].startswith("disagree") or c["class"] in ("accepts_rejected", "protocol")]


# Seeded changes to a real outcome. Each one must turn an `agree` cell into a disagreement,
# or the comparison is vacuous for that field.
def plants(o: dict) -> list[tuple[str, dict]]:
    out = []
    if o["status"] == "safe":
        out.append(("verdict", {**o, "status": "violation", "property": "Planted::p", "trace": []}))
        if "distinct" in o:
            out.append(("distinct", {**o, "distinct": o["distinct"] + 1}))
    elif o["status"] in UNSAFE:
        out.append(("verdict", {**o, "status": "safe", "distinct": 1, "trace": None}))
        if o["status"] == "violation":
            out.append(("property", {**o, "property": o["property"] + "_planted"}))
        if o.get("trace"):
            out.append(("trace_length", {**o, "trace": o["trace"] + o["trace"][-1:]}))
    return out
