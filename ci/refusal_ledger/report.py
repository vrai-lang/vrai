"""Refusal families of one snapshot, from the inventory and every failing site (#536).

    report.py INVENTORY SITES OUT

Everything is counted from the classifier's catalog, so a first refusal cannot hide the rest.
Constant initializers are tracked by declaration and unsupported source rule, and the
families the issue names (inductive, symmetry, refinement, inheritance, effects) by the
refusal that excludes them.
"""

from __future__ import annotations

from collections import Counter
import json
from pathlib import Path
import sys

from ledger import SiteRecord, load, read_sites
from model import LedgerError, RefusalKind, require


def fields(detail: str) -> dict[str, str]:
    return dict(part.split("=", 1) for part in detail.split(";") if "=" in part)


def report(inventory_path: Path, sites_path: Path) -> dict:
    inv = load(inventory_path)
    sites: dict[str, SiteRecord] = read_sites(sites_path)
    require({i.key for i in inv.identities} == set(sites), "classifier output covers other identities")
    constants: Counter[tuple[str, str, str]] = Counter()
    entry_keys: Counter[str] = Counter()
    for i in inv.identities:
        for r in sites[i.key].refusals:
            f = fields(r.detail)
            if r.kind is RefusalKind.CONST_VALUE:
                constants[(i.key, f["key"], f["rule"])] += 1
            elif r.kind is RefusalKind.REQUEST:
                entry_keys[f["key"]] += 1
    first = Counter(s.first.kind.value for s in sites.values() if s.first)
    return {
        "snapshot": inv.snapshot, "revision": inv.revision, "inventory_sha256": inv.digest(),
        "identities": len(inv.identities),
        "admitted_identities": sum(s.in_scope for s in sites.values()),
        "first_refusal": dict(sorted(first.items())),
        "inheritance": {"based": sum(1 for i in inv.identities if i.base_chain)},
        "stateless": {"no_requests": sum(1 for i in inv.identities if not i.requests)},
        "request_entries_refused": dict(sorted(entry_keys.items())),
        "deferred_constant_initializers": {
            "sites": sum(constants.values()),
            "identities": len({k[0] for k in constants}),
            "by_rule": dict(sorted(Counter(k[2] for k in constants.elements()).items())),
            "by_declaration": [{"identity": k[0], "declaration": k[1], "rule": k[2], "sites": n}
                               for k, n in sorted(constants.items())],
        },
    }


if __name__ == "__main__":
    if len(sys.argv) != 4:
        sys.exit(__doc__)
    out = Path(sys.argv[3])
    try:
        require(not out.exists(), f"{out} exists")
        out.write_text(json.dumps(report(Path(sys.argv[1]), Path(sys.argv[2])), indent=1, sort_keys=True) + "\n")
    except LedgerError as error:
        sys.exit(f"report: {error}")
