"""Validate a census partition and tally producer-supplied decisions only."""

from __future__ import annotations

from collections import Counter
import json
import re
from typing import Any

from partition import Population, canonical, require

MEASURES = ("exact", "opportunities")
DECISIONS = {*MEASURES, "blockers"}
SCHEMA = "vrai.fragment-census/1"


def encode(value: Any) -> bytes:
    return canonical(value) + b"\n"


def decode(data: bytes) -> dict:
    value = json.loads(data, parse_constant=lambda _: require(False, "nonfinite census value"))
    # Canonical round trip also rejects duplicate keys at any depth.
    require(type(value) is dict and encode(value) == data, "noncanonical census document")
    return value


def public_text(value: str) -> bool:
    return (type(value) is str and bool(value.strip()) and value.isprintable() and len(value) <= 1024
            and not re.search(r"(?i)(?<![a-z0-9])/|file://|\\|[a-z]:/|"
                              r"(?:token|password|secret|_key)\s*[=:]|bearer\s", value))


def header(group: Population, revision: str, classifier_sha256: str, catalog: dict) -> dict:
    require(re.fullmatch("[a-f0-9]{40}", revision) and re.fullmatch("[a-f0-9]{64}", classifier_sha256),
            "invalid census provenance")
    require(type(catalog) is dict and set(catalog) == DECISIONS | {"limitations"}, "unexpected catalog fields")
    for field in DECISIONS:
        entries = catalog[field]
        require(type(entries) is dict and all(re.fullmatch("[a-z0-9_-]+", key) and public_text(text)
                                              for key, text in entries.items()), "invalid catalog entry")
    require(catalog["exact"] or catalog["opportunities"], "empty census")
    require(not catalog["exact"].keys() & catalog["opportunities"].keys(), "ambiguous census measure")
    limits = catalog["limitations"]
    require(type(limits) is list and limits and all(map(public_text, limits)), "missing or unsafe limitations")
    return {"schema": SCHEMA, "revision": revision, "classifier_sha256": classifier_sha256,
            "snapshots": group.snapshots, "catalog": catalog}


def validate(decision: dict, catalog: dict) -> None:
    require(type(decision) is dict and set(decision) == DECISIONS, "unexpected decision fields")
    for section in MEASURES:
        values = decision[section]
        require(type(values) is dict and values.keys() == catalog[section].keys(), "incomplete measure set")
        require(all(v is None or type(v) is bool for v in values.values()), "expected true, false or unknown")
    blockers = decision["blockers"]
    require(type(blockers) is list and all(type(b) is str and b in catalog["blockers"] for b in blockers)
            and blockers == sorted(set(blockers)), "foreign, repeated or unordered blockers")


def combine(group: Population, expected: dict, count: int, parts: dict[int, dict]) -> dict:
    slots = group.slots(count)
    require(set(parts) == set(range(count)), "missing or extra census shard")
    result = {}
    for number, keys in enumerate(slots):
        part = parts[number]
        require(type(part) is dict and set(part) == {*expected, "identities"} and
                all(encode(part[k]) == encode(v) for k, v in expected.items()), "foreign census header")
        rows = part["identities"]
        require(type(rows) is list and len(rows) == len(keys), "missing or extra census row")
        for key, row in zip(keys, rows, strict=True):
            meta = group.metadata(key)
            require(type(row) is dict and set(row) == {*meta, *DECISIONS}
                    and all(row[field] == value for field, value in meta.items()), "misassigned census row")
            validate({field: row[field] for field in DECISIONS}, expected["catalog"])
            result[key] = row
    require(result.keys() == group.identities.keys(), "incomplete census")
    return {**expected, "identities": [result[key] for key in sorted(result)]}


def summarize(document: dict) -> dict:
    """A membership list names each match within its own snapshot."""
    summaries = {}
    for snapshot, pin in document["snapshots"].items():
        rows = [row for row in document["identities"] if row["snapshot"] == snapshot]
        require(len(rows) == pin["count"], "snapshot denominator mismatch")
        sections = {}
        for section in MEASURES:
            sections[section] = {}
            for name in document["catalog"][section]:
                values = Counter(r[section][name] for r in rows)
                counts = {"true": values[True], "false": values[False], "unknown": values[None]}
                require(sum(counts.values()) == len(rows), "unaccounted census decision")
                matches = [[r["entry"], r["model"]] for r in rows if r[section][name] is True]
                sections[section][name] = {**counts, "matches": matches}
        totals = Counter(b for row in rows for b in row["blockers"])
        sets = Counter(tuple(row["blockers"]) for row in rows if row["blockers"])
        summaries[snapshot] = {"count": len(rows), **sections,
                               "blockers": {b: totals[b] for b in document["catalog"]["blockers"]},
                               "blocker_sets": [{"blockers": list(s), "count": n} for s, n in sorted(sets.items())]}
    return summaries
