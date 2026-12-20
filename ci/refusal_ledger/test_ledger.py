"""Tool-free tests of the refusal ledger against the real committed inventories (#536).

Each control corrupts the pipeline's output or the inventory, and the ledger must reject it
for the named failure and no other. The committed ledgers must reconcile untouched.
"""

from __future__ import annotations

from dataclasses import replace
import json
from pathlib import Path
import unittest

import ledger
import rows as rows_mod
import temporal
from anchors import ANCHORS
from model import (BASIS, FINITE, REGISTRY, Class, Disposition, Entry, Kind, LedgerError, RefusalKind,
                   parse_entry)

HERE = Path(__file__).resolve().parent
BASELINE = HERE.parent / "baseline/snapshots"
SNAPSHOTS = ("pinned", "current")


def inventory(name: str):
    return ledger.load(BASELINE / f"{name}.json")


def committed(name: str) -> tuple[dict, list[Entry]]:
    return ledger.read(HERE / "snapshots" / f"{name}.ledger.jsonl")


def reject(case: unittest.TestCase, inv, head, entries, *expected: ledger.Failure) -> ledger.Rejected:
    with case.assertRaises(ledger.Rejected) as caught:
        ledger.check(inv, head, entries)
    case.assertEqual(caught.exception.failures(), set(expected), str(caught.exception))
    return caught.exception


def rehead(inv, entries):
    return ledger.header(inv, entries)


class Reconciles(unittest.TestCase):
    def test_committed_ledgers_account_for_every_occurrence(self) -> None:
        for name in SNAPSHOTS:
            inv, (head, entries) = inventory(name), committed(name)
            result = ledger.check(inv, head, entries)
            self.assertEqual(result["entries"], sum(ANCHORS[name].kinds.values()))
            self.assertEqual(sum(result["classes"].values()), result["entries"])

    def test_every_kind_has_its_own_disposition_family(self) -> None:
        for name in SNAPSHOTS:
            for e in committed(name)[1]:
                d = e.disposition
                if e.occurrence.kind in FINITE:
                    self.assertIn(d.cls, (Class.ADMITTED, Class.CERTIFIED, Class.REFUSED))
                else:
                    self.assertEqual((d.cls, d.family), (Class.OUT_OF_SCOPE, e.occurrence.kind))

    def test_snapshots_are_never_pooled(self) -> None:
        inv = inventory("current")
        _, entries = committed("pinned")
        with self.assertRaises(ledger.Rejected):
            ledger.check(inv, rehead(inv, entries), entries)

    def test_every_family_has_reason_owner_and_exit_test(self) -> None:
        self.assertEqual(set(REGISTRY), set(Kind) - set(FINITE))
        for fam in REGISTRY.values():
            self.assertTrue(fam.reason and fam.owner and fam.exit_test)

    def test_refusal_kinds_match_the_classifier(self) -> None:
        text = (HERE.parents[1] / "formal/experimental/scope/ScopeClassify.lean").read_text()
        block = text.split("inductive Refusal where")[1].split("deriving")[0]
        names = [line.split()[1] for line in block.splitlines() if line.strip().startswith("| ")]
        self.assertEqual(names, [k.value for k in RefusalKind])

    def test_all_refusals_are_kept_not_only_the_first(self) -> None:
        refused = [e.disposition for e in committed("pinned")[1] if e.disposition.cls is Class.REFUSED]
        self.assertTrue(any(d.input_refusals and d.input_refusals > 1 for d in refused))
        self.assertTrue(any(d.scope == "element" for d in refused))


class Controls(unittest.TestCase):
    """The three failure modes, each against both snapshots."""

    def each(self):
        for name in SNAPSHOTS:
            inv = inventory(name)
            yield name, inv, committed(name)[1]

    def test_dropped_occurrence(self) -> None:
        for _, inv, entries in self.each():
            kept = entries[:100] + entries[101:]
            reject(self, inv, rehead(inv, kept), kept, ledger.Failure.DROPPED)

    def test_dropped_repeated_occurrence_collapsed_by_text(self) -> None:
        # A pipeline that keys on the entry file and request text, not on the model, loses
        # every equal request after the first (token_ring: bag, fifo, lossy, live).
        for _, inv, entries in self.each():
            seen, kept = set(), []
            for e in entries:
                o = e.occurrence
                k = (o.identity.split()[0], o.kind, o.index, o.item)
                if k not in seen:
                    seen.add(k)
                    kept.append(e)
            self.assertLess(len(kept), len(entries))
            error = reject(self, inv, rehead(inv, kept), kept, ledger.Failure.DROPPED,
                           ledger.Failure.SILENTLY_FILTERED)
            self.assertTrue(any("token_ring.spock" in f.detail for f in error.findings))

    def test_duplicated_occurrence(self) -> None:
        for _, inv, entries in self.each():
            dup = entries + [entries[7]]
            reject(self, inv, rehead(inv, dup), dup, ledger.Failure.DUPLICATED)

    def test_duplicate_survives_a_json_parse_of_the_file(self) -> None:
        for name, inv, entries in self.each():
            path = HERE / "snapshots" / f"{name}.ledger.jsonl"
            lines = path.read_text().splitlines()
            doubled = [lines[0], *lines[1:], lines[3]]
            parsed = [parse_entry(json.loads(x)) for x in doubled[1:]]
            self.assertEqual(len(parsed), len(entries) + 1)
            reject(self, inv, rehead(inv, parsed), parsed, ledger.Failure.DUPLICATED)

    def test_two_dispositions_for_one_occurrence(self) -> None:
        for _, inv, entries in self.each():
            other = replace(entries[0], disposition=Disposition(Class.ADMITTED, basis=BASIS))
            two = entries + [other]
            reject(self, inv, rehead(inv, two), two, ledger.Failure.DUPLICATED)

    def test_silently_filtered_kind(self) -> None:
        for _, inv, entries in self.each():
            kept = [e for e in entries if e.occurrence.kind is not Kind.PROPERTIES]
            error = reject(self, inv, rehead(inv, kept), kept, ledger.Failure.SILENTLY_FILTERED)
            self.assertTrue(any("kind properties" in f.detail for f in error.findings))

    def test_silently_filtered_identity(self) -> None:
        for _, inv, entries in self.each():
            gone = entries[0].occurrence.identity
            kept = [e for e in entries if e.occurrence.identity != gone]
            reject(self, inv, rehead(inv, kept), kept, ledger.Failure.SILENTLY_FILTERED)

    def test_unregistered_out_of_scope_is_a_filter(self) -> None:
        for _, inv, entries in self.each():
            swapped = [replace(e, disposition=Disposition(Class.OUT_OF_SCOPE, family=Kind.PROPERTIES))
                       if e.occurrence.kind is Kind.INVARIANTS else e for e in entries]
            reject(self, inv, rehead(inv, swapped), swapped, ledger.Failure.SILENTLY_FILTERED)

    def test_corrupted_inventory_with_its_digest_recomputed(self) -> None:
        # The inventory loses every temporal request and the ledger agrees with it. The two
        # reconcile against each other, so only the pinned totals can object.
        for name, inv, entries in self.each():
            trimmed = tuple(replace(i, requests=tuple(r for r in i.requests if not r.startswith("properties[")))
                            for i in inv.identities)
            bad = replace(inv, identities=trimmed)
            kept = [e for e in entries if e.occurrence.kind is not Kind.PROPERTIES]
            error = reject(self, bad, rehead(bad, kept), kept, ledger.Failure.ANCHOR)
            self.assertTrue(any("properties" in f.detail for f in error.findings))

    def test_inventory_edited_without_changing_any_total(self) -> None:
        # One request is rewritten in the inventory and the ledger rebuilt from it. Totals
        # and counts still agree, so only the pinned digest can object.
        for name, inv, _ in self.each():
            at = next(i for i, x in enumerate(inv.identities) if x.requests)
            first = inv.identities[at]
            edited = replace(first, requests=(first.requests[0] + " ",) + first.requests[1:])
            bad = replace(inv, identities=inv.identities[:at] + (edited,) + inv.identities[at + 1:])
            sites = ledger.read_sites(HERE / "snapshots" / f"{name}.sites.jsonl")
            entries = ledger.build(bad, sites)
            error = reject(self, bad, rehead(bad, entries), entries, ledger.Failure.ANCHOR)
            self.assertTrue(any("is not the pinned" in f.detail for f in error.findings))

    def test_stale_and_altered_entries(self) -> None:
        for _, inv, entries in self.each():
            stale = [replace(entries[0], occurrence=replace(entries[0].occurrence, source_sha256="0" * 64))] + entries[1:]
            reject(self, inv, rehead(inv, stale), stale, ledger.Failure.STALE)
            altered = [replace(entries[0], occurrence=replace(entries[0].occurrence, item="x"))] + entries[1:]
            reject(self, inv, rehead(inv, altered), altered, ledger.Failure.ALTERED)

    def test_foreign_occurrence(self) -> None:
        for _, inv, entries in self.each():
            foreign = replace(entries[0], occurrence=replace(entries[0].occurrence, index=999))
            extra = entries + [foreign]
            reject(self, inv, rehead(inv, extra), extra, ledger.Failure.FOREIGN)

    def test_classifier_that_admits_an_out_of_scope_family_is_refused(self) -> None:
        inv = inventory("pinned")
        sites = ledger.read_sites(HERE / "snapshots/pinned.sites.jsonl")
        target = next(i for i in inv.identities if any(r.startswith("properties[") for r in i.requests))
        sites[target.key] = replace(sites[target.key], in_scope=True, first=None, refusals=())
        with self.assertRaises(LedgerError):
            ledger.build(inv, sites)

    def test_classifier_output_that_misses_a_model_is_refused(self) -> None:
        inv = inventory("pinned")
        sites = ledger.read_sites(HERE / "snapshots/pinned.sites.jsonl")
        sites.pop(next(iter(sites)))
        with self.assertRaises(LedgerError):
            ledger.build(inv, sites)


class RetainedVerdicts(unittest.TestCase):
    """Certified is an admitted occurrence joined to a retained #586 row by identity."""

    def setUp(self) -> None:
        self.inv = inventory("pinned")
        self.sites = ledger.read_sites(HERE / "snapshots/pinned.sites.jsonl")
        self.rows = rows_mod.unrun(self.inv)
        self.admitted = next(i for i in self.inv.identities if self.sites[i.key].in_scope and i.requests)
        self.refused = next(i for i in self.inv.identities if not self.sites[i.key].in_scope and i.requests)

    def with_row(self, identity, **changes):
        out = []
        for r in self.rows:
            out.append(replace(r, **changes) if r.identity == identity.key else r)
        return out

    def classes(self, rows):
        entries = ledger.build(self.inv, self.sites, rows)
        return [e for e in entries if e.occurrence.identity == self.admitted.key]

    def test_admitted_without_a_retained_row_stays_unverified(self) -> None:
        for rows in (None, self.rows):
            got = self.classes(rows)
            self.assertTrue(got and all(e.disposition.cls is Class.ADMITTED for e in got))

    def test_engine_verdict_joins_by_occurrence_identity(self) -> None:
        reqs = {r: rows_mod.Outcome.ENGINE_CERTIFICATE for r in self.admitted.requests}
        rows = self.with_row(self.admitted, outcome=rows_mod.Outcome.ENGINE_CERTIFICATE,
                             verdict=rows_mod.Verdict.SAFE, requests=reqs)
        got = self.classes(rows)
        self.assertTrue(all(e.disposition.cls is Class.CERTIFIED for e in got))
        self.assertEqual({(e.disposition.retained_outcome, e.disposition.retained_verdict) for e in got},
                         {("engine_certificate", "safe")})

    def test_violation_certifies_only_the_failing_request(self) -> None:
        reqs = {r: rows_mod.Outcome.PROOF_ONLY for r in self.admitted.requests}
        failing = self.admitted.requests[0]
        rows = self.with_row(self.admitted, outcome=rows_mod.Outcome.PROOF_ONLY,
                             verdict=rows_mod.Verdict.VIOLATION, failing_request=failing, requests=reqs)
        got = self.classes(rows)
        self.assertEqual(got[0].disposition.retained_verdict, "violation")
        self.assertTrue(all(e.disposition.cls is Class.ADMITTED for e in got[1:]))

    def test_row_that_refutes_an_admitted_occurrence_is_an_error(self) -> None:
        for bad in (rows_mod.Outcome.UNSUPPORTED, rows_mod.Outcome.LOAD_FAILURE, rows_mod.Outcome.VERIFIER_FAILURE):
            reqs = {r: bad for r in self.admitted.requests}
            rows = self.with_row(self.admitted, outcome=bad, requests=reqs)
            with self.assertRaisesRegex(LedgerError, "the classifier admits it"):
                ledger.build(self.inv, self.sites, rows)

    def test_row_that_certifies_a_refused_occurrence_is_an_error(self) -> None:
        reqs = {r: rows_mod.Outcome.ENGINE_CERTIFICATE for r in self.refused.requests}
        rows = self.with_row(self.refused, outcome=rows_mod.Outcome.ENGINE_CERTIFICATE,
                             verdict=rows_mod.Verdict.SAFE, requests=reqs)
        with self.assertRaisesRegex(LedgerError, "classifier does not admit it"):
            ledger.build(self.inv, self.sites, rows)

    def test_rows_of_another_snapshot_are_refused(self) -> None:
        rows = rows_mod.unrun(inventory("current"))
        with self.assertRaises(LedgerError):
            ledger.build(self.inv, self.sites, rows)


class TemporalReconciliation(unittest.TestCase):
    """The pinned ledger meets the historical diagnostics: 41 unsupported translator requests in 33 models."""

    def setUp(self) -> None:
        self.entries = committed("pinned")[1]
        self.history = temporal.read_historical()

    def test_reconciles(self) -> None:
        result = temporal.reconcile(self.entries, self.history)
        self.assertEqual((result["unsupported_translator"], result["models"], result["temporal"]), (41, 33, 151))

    def test_a_lost_diagnostic_is_refused(self) -> None:
        with self.assertRaisesRegex(LedgerError, "no historical diagnostic"):
            temporal.reconcile(self.entries, self.history[1:])

    def test_a_dropped_occurrence_is_refused(self) -> None:
        first = next(i for i, e in enumerate(self.entries) if e.occurrence.kind is Kind.PROPERTIES)
        with self.assertRaisesRegex(LedgerError, "has 150"):
            temporal.reconcile(self.entries[:first] + self.entries[first + 1:], self.history)

    def test_a_relabelled_translator_failure_is_refused(self) -> None:
        i = next(i for i, d in enumerate(self.history) if d.translator_unsupported)
        history = list(self.history)
        history[i] = replace(history[i], cli="established", error=None)
        with self.assertRaisesRegex(LedgerError, "historical outcomes differ"):
            temporal.reconcile(self.entries, history)

    def test_a_translator_failure_recast_as_another_unsupported_reason_is_refused(self) -> None:
        i = next(i for i, d in enumerate(self.history) if d.translator_unsupported)
        history = list(self.history)
        history[i] = replace(history[i], cli="unsupported:shape", error=None)
        with self.assertRaisesRegex(LedgerError, "not 41 across 33"):
            temporal.reconcile(self.entries, history)

    def test_an_exchanged_diagnostic_is_refused(self) -> None:
        history = list(self.history)
        history[0] = replace(history[0], name="State::nowhere")
        with self.assertRaisesRegex(LedgerError, "no historical diagnostic"):
            temporal.reconcile(self.entries, history)


class Regenerates(unittest.TestCase):
    def test_committed_ledger_is_what_the_committed_sites_produce(self) -> None:
        for name in SNAPSHOTS:
            inv = inventory(name)
            entries = ledger.build(inv, ledger.read_sites(HERE / "snapshots" / f"{name}.sites.jsonl"))
            lines = [json.dumps(ledger.header(inv, entries), sort_keys=True)] + [json.dumps(e.to_json(), sort_keys=True) for e in entries]
            self.assertEqual("\n".join(lines) + "\n", (HERE / "snapshots" / f"{name}.ledger.jsonl").read_text())


if __name__ == "__main__":
    unittest.main()
