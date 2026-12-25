"""Reconcile the pinned ledger's temporal occurrences with the historical diagnostics (#536).

research/translation-gaps records, for each pinned model, every temporal request with its
CLI outcome and translator error. Every `properties` occurrence of the pinned ledger must
meet exactly one historical diagnostic and the reverse. The 41 unsupported translator
requests across 33 models, and the other outcomes, are anchored below.

    temporal.py LEDGER ROWS      reconcile the ledger with the history and the committed per-occurrence rows
    temporal.py build LEDGER OUT write the per-occurrence rows
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
import json
from pathlib import Path
import sys

from model import Entry, Kind, LedgerError, require
from ledger import read

HISTORICAL = Path(__file__).resolve().parents[2] / "research/translation-gaps/inventory.jsonl"

# From research/translation-gaps/README.md and its census row.
TEMPORAL_REQUESTS = 151
TRANSLATOR_UNSUPPORTED = 41
TRANSLATOR_UNSUPPORTED_MODELS = 33
OUTCOMES = {"established": 55, "unchecked": 25, "unknown": 6, "unsupported": 65}


@dataclass(frozen=True)
class Diagnostic:
    """One historical temporal request: its CLI outcome and the translator error, if any."""

    model: str
    name: str
    cli: str
    error: str | None

    @property
    def outcome(self) -> str:
        return self.cli.split(":")[0]

    @property
    def translator_unsupported(self) -> bool:
        return self.error is not None and self.error.startswith("translator")


def read_historical(path: Path = HISTORICAL) -> list[Diagnostic]:
    found = []
    for line in path.read_text().splitlines()[1:]:
        data = json.loads(line)
        for key, value in data["requests"].items():
            if key.startswith("temporal "):
                found.append(Diagnostic(data["model"], key[len("temporal "):], value["cli"], value["error"]))
    return found


@dataclass(frozen=True)
class TemporalRow:
    """One temporal occurrence with the historical diagnostic it meets."""

    identity: str
    index: int
    item: str
    cli: str
    error: str | None

    def to_json(self) -> dict:
        return {"identity": self.identity, "index": self.index, "item": self.item, "cli": self.cli,
                "error": self.error}


def build(entries: list[Entry], history: list[Diagnostic]) -> list[TemporalRow]:
    """Pair each temporal occurrence with its diagnostic by identity and written name."""
    names = Counter((d.model, d.name) for d in history)
    require(max(names.values(), default=1) == 1, "a model repeats a temporal request name; pairing would be ambiguous")
    by_name = {(d.model, d.name): d for d in history}
    rows = []
    for e in entries:
        o = e.occurrence
        if o.kind is Kind.PROPERTIES:
            d = by_name.get((o.identity, o.item))
            require(d is not None, f"{o.identity} {o.item} has no historical diagnostic")
            assert d is not None
            rows.append(TemporalRow(o.identity, o.index, o.item, d.cli, d.error))
    return rows


def read_rows(path: Path) -> list[TemporalRow]:
    return [TemporalRow(**json.loads(line)) for line in path.read_text().splitlines()]


def reconcile(entries: list[Entry], history: list[Diagnostic], rows: list[TemporalRow]) -> dict:
    """Every pinned temporal occurrence meets one diagnostic, and the anchored counts hold."""
    ours = Counter((e.occurrence.identity, e.occurrence.item) for e in entries if e.occurrence.kind is Kind.PROPERTIES)
    theirs = Counter((d.model, d.name) for d in history)
    require(sum(ours.values()) == TEMPORAL_REQUESTS, f"ledger has {sum(ours.values())} temporal occurrences, not {TEMPORAL_REQUESTS}")
    lost = sorted((ours - theirs).elements())
    extra = sorted((theirs - ours).elements())
    require(not lost, f"{len(lost)} temporal occurrences have no historical diagnostic, e.g. {lost[:2]}")
    require(not extra, f"{len(extra)} historical diagnostics have no ledger occurrence, e.g. {extra[:2]}")
    require(len(history) == TEMPORAL_REQUESTS, f"history has {len(history)} temporal requests, not {TEMPORAL_REQUESTS}")
    outcomes = Counter(d.outcome for d in history)
    require(dict(outcomes) == OUTCOMES, f"historical outcomes differ from the pinned ones: {dict(outcomes)}")
    translator = [d for d in history if d.translator_unsupported]
    models = {d.model for d in translator}
    require((len(translator), len(models)) == (TRANSLATOR_UNSUPPORTED, TRANSLATOR_UNSUPPORTED_MODELS),
            f"unsupported translator requests are {len(translator)} across {len(models)} models, "
            f"not {TRANSLATOR_UNSUPPORTED} across {TRANSLATOR_UNSUPPORTED_MODELS}")
    for e in entries:
        if e.occurrence.kind is Kind.PROPERTIES:
            require(e.disposition.family is Kind.PROPERTIES, f"{e.occurrence.identity}: temporal occurrence is not in the temporal family")
    require(rows == build(entries, history), "the per-occurrence diagnostics differ from the history and the ledger")
    reasons = Counter(d.cli for d in translator)
    return {"temporal": len(history), "unsupported_translator": len(translator), "models": len(models),
            "outcomes": dict(sorted(outcomes.items())), "translator_reasons": dict(sorted(reasons.items()))}


if __name__ == "__main__":
    try:
        if len(sys.argv) == 4 and sys.argv[1] == "build":
            out = Path(sys.argv[3])
            require(not out.exists(), f"{out} exists")
            built = build(read(Path(sys.argv[2]))[1], read_historical())
            out.write_text("".join(json.dumps(r.to_json(), sort_keys=True) + "\n" for r in built))
            print(f"{len(built)} temporal rows")
        elif len(sys.argv) == 3:
            print(json.dumps(reconcile(read(Path(sys.argv[1]))[1], read_historical(), read_rows(Path(sys.argv[2]))),
                             sort_keys=True))
        else:
            sys.exit(__doc__)
    except LedgerError as error:
        sys.exit(f"temporal: {error}")
