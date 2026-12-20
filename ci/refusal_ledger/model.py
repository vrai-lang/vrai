"""Typed occurrences and dispositions of the #536 refusal ledger.

One entry per request occurrence of one inventory snapshot. An occurrence is named by
snapshot, identity, source digest, request kind and index, so two equal requests are two
occurrences. A disposition is exactly one of: certified, refused with a typed reason, or out
of scope with a registered family. There is no default disposition.
"""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
import re
from typing import Any


class LedgerError(Exception):
    """A ledger, its inputs or its parse is inconsistent."""


def require(ok: bool, message: str) -> None:
    if not ok:
        raise LedgerError(message)


class Kind(str, Enum):
    ASSUMPTIONS = "assumptions"
    INVARIANTS = "invariants"
    STEP_PROPERTIES = "step_properties"
    PROPERTIES = "properties"
    INDUCTIVE = "inductive"
    RANKINGS = "rankings"
    REFINES = "refines"


# The finite safety classifier reads exactly these two request lists.
FINITE = (Kind.ASSUMPTIONS, Kind.INVARIANTS)


class RefusalKind(str, Enum):
    """One per constructor of the classifier's `Refusal`, in catalog rank order."""

    UNITS = "units"
    FRAME = "frame"
    ORDER = "order"
    REQUEST = "request"
    STRENGTHENING = "strengthening"
    SETTING = "setting"
    DECLARATION = "declaration"
    RECURSION = "recursion"
    FORWARD_CALL = "forwardCall"
    EXPRESSION = "expression"
    CONST_VALUE = "constValue"
    LITERAL = "literal"
    BOUNDS = "bounds"
    DEPTH = "depth"
    GENERIC = "generic"


@dataclass(frozen=True)
class Refusal:
    """A classifier refusal: its typed kind, the rest of its evidence, and its source span."""

    kind: RefusalKind
    detail: str
    lo: int | None
    hi: int | None

    def to_json(self) -> dict[str, Any]:
        return {"kind": self.kind.value, "detail": self.detail, "lo": self.lo, "hi": self.hi}


def parse_refusal(data: Any) -> Refusal:
    require(isinstance(data, dict) and "kind" in data, f"malformed refusal {data!r}")
    try:
        kind = RefusalKind(data["kind"])
    except ValueError:
        raise LedgerError(f"unknown refusal kind {data['kind']!r}") from None
    rest = {k: v for k, v in data.items() if k not in ("kind", "lo", "hi")}
    detail = ";".join(f"{k}={rest[k]}" for k in sorted(rest))
    return Refusal(kind, detail, data.get("lo"), data.get("hi"))


def load_refusal(data: Any) -> Refusal:
    """Read back a refusal as `Refusal.to_json` wrote it."""
    require(isinstance(data, dict) and set(data) == {"kind", "detail", "lo", "hi"}, f"malformed stored refusal {data!r}")
    try:
        return Refusal(RefusalKind(data["kind"]), data["detail"], data["lo"], data["hi"])
    except ValueError:
        raise LedgerError(f"unknown refusal kind {data['kind']!r}") from None


@dataclass(frozen=True)
class Family:
    """A request family outside the finite safety fragment, with its owner and exit test."""

    kind: Kind
    reason: str
    owner: str
    exit_test: str


REGISTRY: dict[Kind, Family] = {f.kind: f for f in (
    Family(Kind.STEP_PROPERTIES,
           "relates the states before and after one step; the finite classifier reads state invariants only",
           "#248", "the classifier admits step_properties entries and a receipt binds their slots"),
    Family(Kind.PROPERTIES,
           "temporal formulas are searched or translated by a separate path, not certified by finite safety",
           "#175, #176", "a retained search or translation result for each temporal request, reconciled by this ledger"),
    Family(Kind.INDUCTIVE,
           "a user-supplied inductive strengthening is not read by the finite classifier",
           "#557", "inductive requests produce checked obligations bound to the classifier"),
    Family(Kind.RANKINGS,
           "ranking functions are termination evidence, not finite safety",
           "#248", "the classifier admits rankings entries and a receipt binds their slots"),
    Family(Kind.REFINES,
           "a refinement claim relates two models; the classifier selects one model",
           "#248", "the classifier admits refines entries and a receipt binds their slots"),
)}


@dataclass(frozen=True)
class Occurrence:
    snapshot: str
    revision: str
    identity: str
    source_sha256: str
    kind: Kind
    index: int
    item: str

    @property
    def key(self) -> tuple[str, str, str, int]:
        return (self.snapshot, self.identity, self.kind.value, self.index)

    def to_json(self) -> dict[str, Any]:
        return {"snapshot": self.snapshot, "revision": self.revision, "identity": self.identity,
                "source_sha256": self.source_sha256, "kind": self.kind.value, "index": self.index,
                "item": self.item}


REQUEST = re.compile(r"([a-z_]+)\[(\d+)\]:(.*)", re.S)


def parse_request(text: str) -> tuple[Kind, int, str]:
    match = REQUEST.fullmatch(text)
    require(match is not None, f"malformed request identity {text[:40]!r}")
    assert match is not None
    try:
        kind = Kind(match.group(1))
    except ValueError:
        raise LedgerError(f"request kind {match.group(1)!r} is not a ledger kind") from None
    return kind, int(match.group(2)), match.group(3)


class Class(str, Enum):
    ADMITTED = "admitted"  # the classifier accepted it; no retained verdict is joined
    CERTIFIED = "certified"  # admitted, and joined to a retained engine verdict
    REFUSED = "refused"
    OUT_OF_SCOPE = "out_of_scope"


@dataclass(frozen=True)
class Disposition:
    """What became of one occurrence. The fields a class does not use stay empty."""

    cls: Class
    basis: str | None = None  # admitted or certified: what admitted it
    retained_outcome: str | None = None  # certified: the retained row's request outcome
    retained_verdict: str | None = None  # certified: safe, or violation at this request
    refusal: Refusal | None = None  # refused: the typed reason
    scope: str | None = None  # refused: "element" (its own) or "model" (blocked by the input)
    first: Refusal | None = None  # refused: the input's first refusal
    input_refusals: int | None = None  # refused: every failing site of the input
    family: Kind | None = None  # out of scope: a registered family
    evidence: str | None = None  # out of scope: "request" (the classifier refused the kind) or "inherited"

    def to_json(self) -> dict[str, Any]:
        return {"class": self.cls.value, "basis": self.basis,
                "retained_outcome": self.retained_outcome, "retained_verdict": self.retained_verdict,
                "refusal": self.refusal.to_json() if self.refusal else None, "scope": self.scope,
                "first": self.first.to_json() if self.first else None,
                "input_refusals": self.input_refusals, "family": self.family.value if self.family else None, "evidence": self.evidence}


DISPOSITION_FIELDS = {"class", "basis", "retained_outcome", "retained_verdict", "refusal", "scope", "first", "input_refusals", "family", "evidence"}
BASIS = "classifier_admitted"
# How an out-of-scope occurrence is tied to the classifier. "request": the classifier refused a
# request entry of this kind (or a strengthening, for inductive). "inherited": the setting comes
# from a base model, which the classifier does not read, and it refused the input at its base.
EVIDENCE = ("request", "inherited")
# Row outcomes that carry a retained engine verdict (#586): an engine certificate or a checked proof.
CERTIFYING = ("engine_certificate", "proof_only")


def parse_disposition(data: Any) -> Disposition:
    require(isinstance(data, dict) and set(data) == DISPOSITION_FIELDS, "disposition fields differ")
    try:
        cls = Class(data["class"])
        family = Kind(data["family"]) if data["family"] is not None else None
    except ValueError as error:
        raise LedgerError(f"unknown disposition value: {error}") from None
    refusal = load_refusal(data["refusal"]) if data["refusal"] is not None else None
    first = load_refusal(data["first"]) if data["first"] is not None else None
    d = Disposition(cls, data["basis"], data["retained_outcome"], data["retained_verdict"], refusal,
                    data["scope"], first, data["input_refusals"], family, data["evidence"])
    bare = None is d.refusal is d.family is d.scope is d.first
    shape = {
        Class.ADMITTED: d.basis == BASIS and bare and d.retained_outcome is None is d.retained_verdict,
        Class.CERTIFIED: (d.basis == BASIS and bare and d.retained_outcome in CERTIFYING
                          and d.retained_verdict in ("safe", "violation")),
        Class.REFUSED: (d.refusal is not None and d.scope in ("element", "model") and d.first is not None
                        and d.input_refusals is not None and d.basis is None and d.family is None
                        and d.retained_outcome is None is d.retained_verdict),
        Class.OUT_OF_SCOPE: (d.family is not None and d.evidence in EVIDENCE and d.basis is None
                             and d.refusal is None and d.scope is None and d.retained_outcome is None is d.retained_verdict),
    }
    require(shape[cls], f"a {cls.value} disposition carries the wrong fields")
    return d


@dataclass(frozen=True)
class Entry:
    occurrence: Occurrence
    disposition: Disposition

    def to_json(self) -> dict[str, Any]:
        return {"occurrence": self.occurrence.to_json(), "disposition": self.disposition.to_json()}


OCCURRENCE_FIELDS = {"snapshot", "revision", "identity", "source_sha256", "kind", "index", "item"}


def parse_entry(data: Any) -> Entry:
    require(isinstance(data, dict) and set(data) == {"occurrence", "disposition"}, "entry fields differ")
    o = data["occurrence"]
    require(isinstance(o, dict) and set(o) == OCCURRENCE_FIELDS, "occurrence fields differ")
    try:
        kind = Kind(o["kind"])
    except ValueError:
        raise LedgerError(f"unknown request kind {o['kind']!r}") from None
    occ = Occurrence(o["snapshot"], o["revision"], o["identity"], o["source_sha256"], kind, o["index"], o["item"])
    return Entry(occ, parse_disposition(data["disposition"]))
