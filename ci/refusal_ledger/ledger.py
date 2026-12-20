"""The occurrence-level refusal ledger (#536).

    ledger.py build INVENTORY SITES OUT [ROWS]   dispose every occurrence with the classifier's output;
                                             ROWS are #586 result rows that retain engine verdicts
    ledger.py check INVENTORY LEDGER SITES [ROWS]   reconcile a ledger with its inventory, anchors and classifier
    ledger.py summary LEDGER

`build` joins the inventory (#586) to `sites.jsonl` (the accepted classifier, every failing
site) and gives each occurrence exactly one disposition. There is no default. `check` fails
on a dropped, duplicated or silently filtered occurrence, and on an inventory that no longer
matches the figures pinned in `anchors.py`.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from enum import Enum
import json
from pathlib import Path
import sys

from anchors import ANCHORS, Anchor
from model import (BASIS, CERTIFYING, FINITE, REGISTRY, Class, Disposition, Entry, Kind, LedgerError, Occurrence, Refusal,
                   RefusalKind,
                   parse_entry, parse_refusal, parse_request, require)

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "baseline"))
from inventory import Identity, Inventory, load  # noqa: E402
from rows import Outcome, Row, RowError, Verdict, aggregate, read_rows  # noqa: E402


class Failure(str, Enum):
    DROPPED = "dropped"
    DUPLICATED = "duplicated"
    SILENTLY_FILTERED = "silently_filtered"
    FOREIGN = "foreign"
    STALE = "stale"
    ALTERED = "altered"
    ANCHOR = "anchor"
    DISPOSITION = "disposition"


@dataclass(frozen=True)
class Finding:
    failure: Failure
    detail: str


class Rejected(Exception):
    """The ledger does not account for its inventory."""

    def __init__(self, findings: list[Finding]) -> None:
        self.findings = findings
        super().__init__("; ".join(f"{f.failure.value}: {f.detail}" for f in findings[:6])
                         + (f" (+{len(findings) - 6} more)" if len(findings) > 6 else ""))

    def failures(self) -> set[Failure]:
        return {f.failure for f in self.findings}


@dataclass(frozen=True)
class SiteRecord:
    """The classifier's account of one model: every failing site, and each request element."""

    in_scope: bool
    first: Refusal | None
    refusals: tuple[Refusal, ...]
    elements: tuple[tuple[str, int, Refusal | None], ...]  # (list, index, own refusal)


def parse_site(data: dict) -> SiteRecord:
    first = parse_refusal(data["first"]) if data["first"] is not None else None
    refusals = tuple(parse_refusal(r) for r in data["refusals"])
    require(data["in_scope"] == (first is None) and (not data["in_scope"] or not refusals),
            f"{data['entry']} {data['model']}: scope and refusals disagree")
    require(first is None or refusals, f"{data['entry']} {data['model']}: refused with no failing site")
    elements = tuple((e["list"], e["index"], parse_refusal(e["refusal"]) if e["refusal"] else None)
                     for e in data["elements"])
    return SiteRecord(data["in_scope"], first, refusals, elements)


def read_sites(path: Path) -> dict[str, SiteRecord]:
    found: dict[str, SiteRecord] = {}
    for line in path.read_text().splitlines():
        data = json.loads(line)
        key = f"{data['entry']} {data['model']}"
        require(key not in found, f"classifier output repeats {key}")
        found[key] = parse_site(data)
    return found


def occurrences(inv: Inventory, identity: Identity) -> list[Occurrence]:
    out = []
    for text in identity.requests:
        kind, index, item = parse_request(text)
        out.append(Occurrence(inv.snapshot, inv.revision, identity.key, identity.source_sha256, kind, index, item))
    return out


def inherited(identity: Identity, kind: Kind) -> bool:
    """The kind's setting comes from a base model, whose entries the classifier does not read."""
    return any(s.name == kind.value and s.origin != identity.model for s in identity.settings)


def own_refusal(identity: Identity, site: SiteRecord, occ: Occurrence, same: int) -> Refusal | None:
    """The occurrence's own element refusal, when its source index is unambiguous.

    A setting inherited from a base model is not an element of the selected model, and a
    repeated list entry restarts the index, so the join is made only for a setting the model
    wrote itself whose element count equals the inventory's for that list.
    """
    if inherited(identity, occ.kind):
        return None
    mine = [e for e in site.elements if e[0] == occ.kind.value]
    if len(mine) != same:
        return None
    return next((r for _, i, r in mine if i == occ.index), None)


def kind_refused(site: SiteRecord, kind: Kind) -> bool:
    """The classifier refused a request entry of this kind, or a strengthening for inductive."""
    return any((r.kind is RefusalKind.REQUEST and f"key={kind.value}" in r.detail.split(";"))
               or (kind is Kind.INDUCTIVE and r.kind is RefusalKind.STRENGTHENING) for r in site.refusals)


def base_refused(site: SiteRecord) -> bool:
    return any(r.kind is RefusalKind.FRAME and "key=base" in r.detail.split(";") for r in site.refusals)


REFUTING = (Outcome.UNSUPPORTED, Outcome.LOAD_FAILURE, Outcome.VERIFIER_FAILURE)


def retained(identity: Identity, occ: Occurrence, row: Row | None, admitted: bool) -> tuple[str, str] | None:
    """The retained engine verdict of an occurrence from its #586 row, or None.

    A row that contradicts the classifier is an error: a certification of an occurrence the
    classifier does not admit, or a refusal, load or verifier failure of one it admits.
    """
    if row is None:
        return None
    where = f"{identity.key} {occ.kind.value}[{occ.index}]"
    outcome = row.requests[f"{occ.kind.value}[{occ.index}]:{occ.item}"]
    if not admitted:
        require(outcome.value not in CERTIFYING, f"{where}: the row certifies it ({outcome.value}) but the classifier does not admit it")
        return None
    require(outcome not in REFUTING, f"{where}: the row says {outcome.value} but the classifier admits it")
    if outcome.value not in CERTIFYING:
        return None
    key = f"{occ.kind.value}[{occ.index}]:{occ.item}"
    if row.verdict is Verdict.SAFE:
        return outcome.value, "safe"
    if row.failing_request == key:
        return outcome.value, "violation"
    return None  # a violation elsewhere in the row says nothing about this request


def dispose(identity: Identity, site: SiteRecord, occ: Occurrence, same: int, row: Row | None = None) -> Disposition:
    if occ.kind not in FINITE:
        require(not site.in_scope, f"{identity.key}: the classifier admits an input with {occ.kind.value} requests")
        retained(identity, occ, row, False)
        if kind_refused(site, occ.kind):
            return Disposition(Class.OUT_OF_SCOPE, family=occ.kind, evidence="request")
        require(inherited(identity, occ.kind) and base_refused(site),
                f"{identity.key}: no classifier refusal of a {occ.kind.value} entry, and not refused at its base")
        return Disposition(Class.OUT_OF_SCOPE, family=occ.kind, evidence="inherited")
    if site.in_scope:
        found = retained(identity, occ, row, True)
        if found is None:
            return Disposition(Class.ADMITTED, basis=BASIS)
        return Disposition(Class.CERTIFIED, basis=BASIS, retained_outcome=found[0], retained_verdict=found[1])
    assert site.first is not None
    retained(identity, occ, row, False)
    own = own_refusal(identity, site, occ, same)
    return Disposition(Class.REFUSED, refusal=own or site.first, scope="element" if own else "model",
                       first=site.first, input_refusals=len(site.refusals))


def build(inv: Inventory, sites: dict[str, SiteRecord], rows: list[Row] | None = None) -> list[Entry]:
    """Dispose every occurrence. `rows` are #586 result rows of this snapshot, if any ran."""
    keys = {i.key for i in inv.identities}
    require(keys == set(sites), f"classifier output covers other identities: missing "
                                f"{sorted(keys - set(sites))[:3]}, extra {sorted(set(sites) - keys)[:3]}")
    by_identity: dict[str, Row] = {}
    if rows is not None:
        try:
            aggregate(inv, rows)
        except RowError as error:
            raise LedgerError(f"rows do not reconcile with the inventory: {error}") from None
        by_identity = {r.identity: r for r in rows}
    entries = []
    for identity in inv.identities:
        occs = occurrences(inv, identity)
        counts = Counter(o.kind for o in occs)
        row = by_identity.get(identity.key)
        entries += [Entry(o, dispose(identity, sites[identity.key], o, counts[o.kind], row)) for o in occs]
    return entries


def header(inv: Inventory, entries: list[Entry]) -> dict:
    return {"snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": inv.digest(),
            "entries": len(entries)}


def write(path: Path, inv: Inventory, entries: list[Entry]) -> None:
    require(not path.exists(), f"{path} exists")
    lines = [json.dumps(header(inv, entries), sort_keys=True)] + [json.dumps(e.to_json(), sort_keys=True) for e in entries]
    path.write_text("\n".join(lines) + "\n")


def read(path: Path) -> tuple[dict, list[Entry]]:
    """Parse a ledger as a list: a repeated occurrence stays repeated, never collapsed."""
    lines = path.read_text().splitlines()
    require(bool(lines), f"{path} is empty")
    return json.loads(lines[0]), [parse_entry(json.loads(line)) for line in lines[1:]]


def check_anchor(inv: Inventory, anchor: Anchor) -> list[Finding]:
    found = []
    totals = Counter()
    for identity in inv.identities:
        for text in identity.requests:
            totals[parse_request(text)[0].value] += 1
    if inv.digest() != anchor.inventory_sha256 or inv.revision != anchor.revision:
        found.append(Finding(Failure.ANCHOR, f"{inv.snapshot} inventory {inv.digest()[:16]} at {inv.revision[:9]} "
                                             f"is not the pinned {anchor.inventory_sha256[:16]} at {anchor.revision[:9]}"))
    if len(inv.identities) != anchor.identities:
        found.append(Finding(Failure.ANCHOR, f"{inv.snapshot} has {len(inv.identities)} identities, not {anchor.identities}"))
    if dict(totals) != anchor.kinds:
        diff = {k: (totals.get(k, 0), anchor.kinds.get(k, 0)) for k in sorted(totals.keys() | anchor.kinds.keys())
                if totals.get(k, 0) != anchor.kinds.get(k, 0)}
        found.append(Finding(Failure.ANCHOR, f"{inv.snapshot} request totals differ from the pinned ones (got, pinned): {diff}"))
    return found


def check(inv: Inventory, head: dict, entries: list[Entry], anchors: dict[str, Anchor] = ANCHORS,
          sites: dict[str, SiteRecord] | None = None, rows: list[Row] | None = None) -> dict:
    """Reconcile entries against the inventory. Raises Rejected with every finding.

    With the classifier's `sites` (and any retained `rows`), every disposition is also
    recomputed, so a refusal turned admitted, a fabricated certification or a swapped reason
    is a finding and not just a difference from a regenerated file.
    """
    found: list[Finding] = []
    if inv.snapshot in anchors:
        found += check_anchor(inv, anchors[inv.snapshot])
    else:
        found.append(Finding(Failure.ANCHOR, f"snapshot {inv.snapshot} has no pinned anchor"))
    if head != header(inv, entries):
        found.append(Finding(Failure.ANCHOR, "ledger header differs from its inventory and entries"))
    expected = {o.key: o for i in inv.identities for o in occurrences(inv, i)}
    seen = Counter(e.occurrence.key for e in entries)
    for key, n in sorted(seen.items()):
        if n > 1:
            found.append(Finding(Failure.DUPLICATED, f"{key[1]} {key[2]}[{key[3]}] appears {n} times"))
        if key not in expected:
            found.append(Finding(Failure.FOREIGN, f"{key[1]} {key[2]}[{key[3]}] is not in the inventory"))
    missing = sorted(set(expected) - set(seen))
    by_kind = Counter(k[2] for k in expected)
    by_identity = Counter(k[1] for k in expected)
    gone_kind = Counter(k[2] for k in missing)
    gone_identity = Counter(k[1] for k in missing)
    whole = ({f"kind {k}" for k, n in gone_kind.items() if n == by_kind[k]}
             | {f"identity {k}" for k, n in gone_identity.items() if n == by_identity[k]})
    for group in sorted(whole):
        found.append(Finding(Failure.SILENTLY_FILTERED, f"every occurrence of {group} is missing"))
    covered = {m for m in missing if f"kind {m[2]}" in whole or f"identity {m[1]}" in whole}
    for m in missing:
        if m not in covered:
            found.append(Finding(Failure.DROPPED, f"{m[1]} {m[2]}[{m[3]}] has no entry"))
    for e in entries:
        o, d = e.occurrence, e.disposition
        want = expected.get(o.key)
        if want is None:
            continue
        if (o.revision, o.source_sha256) != (want.revision, want.source_sha256):
            found.append(Finding(Failure.STALE, f"{o.identity} {o.kind.value}[{o.index}] was produced from other sources"))
        elif o.item != want.item:
            found.append(Finding(Failure.ALTERED, f"{o.identity} {o.kind.value}[{o.index}] names another request"))
        found += disposition_findings(e)
    if sites is not None and not found:
        try:
            derived = {e.occurrence.key: e.disposition for e in build(inv, sites, rows)}
        except LedgerError as error:
            found.append(Finding(Failure.DISPOSITION, f"the classifier output cannot be rebuilt: {error}"))
        else:
            for e in entries:
                if derived.get(e.occurrence.key) != e.disposition:
                    o = e.occurrence
                    found.append(Finding(Failure.DISPOSITION, f"{o.identity} {o.kind.value}[{o.index}] is "
                                         f"{e.disposition.cls.value}, not what the classifier and rows give"))
    if found:
        raise Rejected(found)
    return summary(entries)


def disposition_findings(e: Entry) -> list[Finding]:
    o, d = e.occurrence, e.disposition
    where = f"{o.identity} {o.kind.value}[{o.index}]"
    if d.cls is Class.OUT_OF_SCOPE:
        fam = REGISTRY.get(d.family) if d.family else None
        if fam is None or d.family is not o.kind or not (fam.reason and fam.owner and fam.exit_test):
            return [Finding(Failure.SILENTLY_FILTERED, f"{where} is out of scope with no registered family, owner and exit test")]
    elif o.kind not in FINITE:
        return [Finding(Failure.DISPOSITION, f"{where} is {d.cls.value} but {o.kind.value} is outside the classifier")]
    elif d.cls is Class.CERTIFIED and (d.retained_outcome is None or d.retained_verdict is None):
        return [Finding(Failure.DISPOSITION, f"{where} is certified with no retained verdict")]
    return []


def summary(entries: list[Entry]) -> dict:
    classes = Counter(e.disposition.cls.value for e in entries)
    refused = Counter(e.disposition.refusal.kind.value for e in entries if e.disposition.refusal)
    out = Counter(e.disposition.family.value for e in entries if e.disposition.family)
    kinds = Counter(e.occurrence.kind.value for e in entries)
    return {"entries": len(entries), "classes": dict(sorted(classes.items())),
            "refused_by_reason": dict(sorted(refused.items())), "out_of_scope_by_family": dict(sorted(out.items())),
            "kinds": dict(sorted(kinds.items()))}


def main(argv: list[str]) -> None:
    if argv[:1] == ["build"] and len(argv) in (4, 5):
        inv = load(Path(argv[1]))
        rows = read_rows(Path(argv[4])) if len(argv) == 5 else None
        entries = build(inv, read_sites(Path(argv[2])), rows)
        write(Path(argv[3]), inv, entries)
        print(f"{inv.snapshot}: {json.dumps(summary(entries), sort_keys=True)}")
    elif argv[:1] == ["check"] and len(argv) in (4, 5):
        inv = load(Path(argv[1]))
        head, entries = read(Path(argv[2]))
        rows = read_rows(Path(argv[4])) if len(argv) == 5 else None
        result = check(inv, head, entries, sites=read_sites(Path(argv[3])), rows=rows)
        print(f"{inv.snapshot}: reconciled {json.dumps(result, sort_keys=True)}")
    elif argv[:1] == ["summary"] and len(argv) == 2:
        print(json.dumps(summary(read(Path(argv[1]))[1]), indent=1, sort_keys=True))
    else:
        sys.exit(__doc__)


if __name__ == "__main__":
    try:
        main(sys.argv[1:])
    except Rejected as error:
        sys.exit(f"ledger rejected: {error}")
    except LedgerError as error:
        sys.exit(f"ledger: {error}")
