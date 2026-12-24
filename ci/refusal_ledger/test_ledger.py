"""Tool-free tests of the refusal ledger against the real committed inventories (#536).

Each control corrupts the pipeline's output or the inventory, and the ledger must reject it
for the named failure and no other. The committed ledgers must reconcile untouched.
"""

from __future__ import annotations

from dataclasses import replace
import json
from collections import Counter
from pathlib import Path
import tempfile
import unittest

import ledger
import report
import rows as rows_mod
import temporal
from anchors import ANCHORS
from model import (BASIS, FINITE, REGISTRY, Class, Disposition, Entry, Kind, LedgerError, Refusal, RefusalKind,
                   parse_entry, parse_request)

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

    def test_owners_and_exit_tests_are_the_registered_ones(self) -> None:
        got = {k: (f.owner, f.exit_test) for k, f in REGISTRY.items()}
        self.assertEqual(got[Kind.STEP_PROPERTIES], ("#535 (under #248)", "translation and certified evaluation of transition predicates"))
        self.assertEqual(got[Kind.RANKINGS], ("#517 (under #248)", "checked ranking obligations connected to the source model"))
        self.assertEqual(got[Kind.REFINES], ("#518 (under #248)", "source-linked refinement evidence across both models"))
        self.assertEqual(got[Kind.PROPERTIES][0], "#175, #176")
        self.assertEqual(got[Kind.INDUCTIVE][0], "#557")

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
        with self.assertRaisesRegex(LedgerError, "the classifier admits an input with properties"):
            ledger.build(inv, sites)

    def test_classifier_output_that_misses_a_model_is_refused(self) -> None:
        inv = inventory("pinned")
        sites = ledger.read_sites(HERE / "snapshots/pinned.sites.jsonl")
        sites.pop(next(iter(sites)))
        with self.assertRaisesRegex(LedgerError, "classifier output covers other identities"):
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
        # No corpus identity admitted by the classifier has two requests, so admit one in the
        # classifier output: the join, not the classifier, is under test.
        identity = next(i for i in self.inv.identities if len(i.requests) >= 2 and all(
            parse_request(r)[0] in FINITE for r in i.requests))
        self.sites[identity.key] = replace(self.sites[identity.key], in_scope=True, first=None, refusals=())
        reqs = {r: rows_mod.Outcome.PROOF_ONLY for r in identity.requests}
        for at in (0, 1):
            rows = [replace(r, outcome=rows_mod.Outcome.PROOF_ONLY, verdict=rows_mod.Verdict.VIOLATION,
                            failing_request=identity.requests[at], requests=reqs) if r.identity == identity.key else r
                    for r in self.rows]
            got = [e for e in ledger.build(self.inv, self.sites, rows) if e.occurrence.identity == identity.key]
            self.assertEqual([e.disposition.cls for e in got][:2],
                             [Class.CERTIFIED if i == at else Class.ADMITTED for i in range(2)])
            self.assertEqual(got[at].disposition.retained_verdict, "violation")

    def test_row_that_certifies_an_out_of_scope_occurrence_is_an_error(self) -> None:
        identity = next(i for i in self.inv.identities if i.requests and all(
            parse_request(r)[0] not in FINITE for r in i.requests))
        reqs = {r: rows_mod.Outcome.PROOF_ONLY for r in identity.requests}
        rows = self.with_row(identity, outcome=rows_mod.Outcome.PROOF_ONLY, verdict=rows_mod.Verdict.SAFE, requests=reqs)
        with self.assertRaisesRegex(LedgerError, "classifier does not admit it"):
            ledger.build(self.inv, self.sites, rows)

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
        with self.assertRaisesRegex(LedgerError, "do not reconcile with the inventory"):
            ledger.build(self.inv, self.sites, rows)


class ClassifierBinding(unittest.TestCase):
    """Every disposition is tied to what the classifier said, and `check` recomputes it."""

    def setUp(self) -> None:
        self.inv = inventory("pinned")
        self.sites = ledger.read_sites(HERE / "snapshots/pinned.sites.jsonl")
        self.head, self.entries = committed("pinned")

    def check(self, entries, head=None):
        return ledger.check(self.inv, head or rehead(self.inv, entries), entries, sites=self.sites)

    def test_committed_ledger_matches_the_classifier(self) -> None:
        self.check(self.entries)

    def test_every_non_finite_occurrence_is_refused_by_its_kind_or_at_its_base(self) -> None:
        for name in SNAPSHOTS:
            inv = inventory(name)
            sites = ledger.read_sites(HERE / "snapshots" / f"{name}.sites.jsonl")
            by_key = {i.key: i for i in inv.identities}
            seen = Counter()
            for e in committed(name)[1]:
                o, d = e.occurrence, e.disposition
                if o.kind in FINITE:
                    continue
                seen[d.evidence] += 1
                site, identity = sites[o.identity], by_key[o.identity]
                if d.evidence == "request":
                    self.assertTrue(ledger.kind_refused(site, o.kind), o.identity)
                else:
                    self.assertEqual(d.evidence, "inherited")
                    self.assertTrue(ledger.inherited(identity, o.kind) and ledger.base_refused(site), o.identity)
            self.assertGreater(seen["inherited"], 0)
            self.assertGreater(seen["request"], seen["inherited"])

    def test_an_unrefused_non_finite_occurrence_is_an_error(self) -> None:
        target = next(i for i in self.inv.identities if any(r.startswith("step_properties[") for r in i.requests)
                      and not i.base_chain)
        site = self.sites[target.key]
        kept = tuple(r for r in site.refusals if not ledger.kind_refused(replace(site, refusals=(r,)), Kind.STEP_PROPERTIES))
        self.sites[target.key] = replace(site, refusals=kept)
        with self.assertRaisesRegex(LedgerError, "no classifier refusal of a step_properties entry"):
            ledger.build(self.inv, self.sites)

    def test_an_inherited_request_needs_the_base_refusal(self) -> None:
        target = next(i for i in self.inv.identities if i.base_chain and any(
            ledger.inherited(i, parse_request(r)[0]) and parse_request(r)[0] not in FINITE for r in i.requests))
        site = self.sites[target.key]
        kept = tuple(r for r in site.refusals if not ledger.base_refused(replace(site, refusals=(r,))))
        other_frame = Refusal(RefusalKind.FRAME, "entry=3;key=init", 0, 1)
        self.sites[target.key] = replace(site, refusals=kept + (other_frame,))
        with self.assertRaisesRegex(LedgerError, "not refused at its base"):
            ledger.build(self.inv, self.sites)

    def test_a_base_refusal_does_not_excuse_a_setting_the_model_wrote(self) -> None:
        # The unbased identity wrote its own step_properties. Giving the input a base refusal
        # while removing the request refusal must not pass as an inherited setting.
        target = next(i for i in self.inv.identities if any(r.startswith("step_properties[") for r in i.requests)
                      and not i.base_chain)
        site = self.sites[target.key]
        kept = tuple(r for r in site.refusals if not ledger.kind_refused(replace(site, refusals=(r,)), Kind.STEP_PROPERTIES))
        base = Refusal(RefusalKind.FRAME, "entry=0;key=base", 0, 1)
        self.sites[target.key] = replace(site, refusals=kept + (base,))
        with self.assertRaisesRegex(LedgerError, "no classifier refusal of a step_properties entry"):
            ledger.build(self.inv, self.sites)

    def test_a_based_identitys_own_setting_uses_its_element_refusal(self) -> None:
        found = 0
        for i in self.inv.identities:
            if i.base_chain and not self.sites[i.key].in_scope:
                for e in self.entries:
                    d = e.disposition
                    if e.occurrence.identity == i.key and d.cls is Class.REFUSED and d.scope == "element":
                        found += 1
        self.assertGreater(found, 0)

    def test_an_element_count_that_disagrees_with_the_inventory_is_not_joined(self) -> None:
        identity = next(i for i in self.inv.identities if not i.base_chain and any(
            e.disposition.scope == "element" and e.occurrence.identity == i.key for e in self.entries))
        site = self.sites[identity.key]
        extra = tuple(site.elements) + (("invariants", 99, None), ("assumptions", 99, None))
        self.sites[identity.key] = replace(site, elements=extra)
        entries = ledger.build(self.inv, self.sites)
        self.assertFalse(any(e.disposition.scope == "element" for e in entries if e.occurrence.identity == identity.key))

    def test_a_refusal_turned_admitted_is_found_by_check(self) -> None:
        i = next(i for i, e in enumerate(self.entries) if e.disposition.cls is Class.REFUSED)
        bad = list(self.entries)
        bad[i] = replace(bad[i], disposition=Disposition(Class.ADMITTED, basis=BASIS))
        with self.assertRaisesRegex(ledger.Rejected, "not what the classifier and rows give"):
            self.check(bad)

    def test_a_fabricated_certification_is_found_by_check(self) -> None:
        i = next(i for i, e in enumerate(self.entries) if e.disposition.cls is Class.ADMITTED)
        bad = list(self.entries)
        bad[i] = replace(bad[i], disposition=Disposition(Class.CERTIFIED, basis=BASIS, retained_outcome="engine_certificate",
                                                         retained_verdict="safe"))
        with self.assertRaisesRegex(ledger.Rejected, "not what the classifier and rows give"):
            self.check(bad)

    def test_swapped_refusal_reasons_are_found_by_check(self) -> None:
        idx = [i for i, e in enumerate(self.entries) if e.disposition.cls is Class.REFUSED]
        a = idx[0]
        b = next(i for i in idx if self.entries[i].disposition.refusal != self.entries[a].disposition.refusal)
        bad = list(self.entries)
        bad[a] = replace(bad[a], disposition=self.entries[b].disposition)
        bad[b] = replace(bad[b], disposition=self.entries[a].disposition)
        with self.assertRaisesRegex(ledger.Rejected, "not what the classifier and rows give"):
            self.check(bad)

    def test_a_stale_header_is_found_by_check(self) -> None:
        head = dict(self.head, entries=self.head["entries"] - 1)
        error = reject_head(self, head)
        self.assertEqual(error.failures(), {ledger.Failure.ANCHOR})
        self.assertIn("header", str(error))

    def test_certified_without_a_retained_verdict_is_a_finding(self) -> None:
        e = replace(self.entries[0], disposition=Disposition(Class.CERTIFIED, basis=BASIS))
        e = replace(next(x for x in self.entries if x.occurrence.kind in FINITE), disposition=e.disposition)
        self.assertEqual([f.failure for f in ledger.disposition_findings(e)], [ledger.Failure.DISPOSITION])
        self.assertIn("no retained verdict", ledger.disposition_findings(e)[0].detail)

    def test_a_finite_only_class_on_another_kind_is_a_finding(self) -> None:
        base = next(x for x in self.entries if x.occurrence.kind is Kind.PROPERTIES)
        for d in (Disposition(Class.ADMITTED, basis=BASIS),
                  Disposition(Class.CERTIFIED, basis=BASIS, retained_outcome="proof_only", retained_verdict="safe")):
            found = ledger.disposition_findings(replace(base, disposition=d))
            self.assertEqual([f.failure for f in found], [ledger.Failure.DISPOSITION])
            self.assertIn("outside the classifier", found[0].detail)

    def test_classifier_output_that_is_refused_with_no_failing_site_is_not_parsed(self) -> None:
        data = {"entry": "e", "model": "m", "in_scope": False, "first": {"kind": "setting", "name": "x"},
                "refusals": [], "elements": []}
        with self.assertRaisesRegex(LedgerError, "refused with no failing site"):
            ledger.parse_site(data)

    def test_classifier_output_that_repeats_a_model_is_not_read(self) -> None:
        line = (HERE / "snapshots/pinned.sites.jsonl").read_text().splitlines()[0]
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "sites.jsonl"
            path.write_text(line + "\n" + line + "\n")
            with self.assertRaisesRegex(LedgerError, "classifier output repeats"):
                ledger.read_sites(path)


def reject_head(case, head):
    inv = inventory("pinned")
    entries = committed("pinned")[1]
    with case.assertRaises(ledger.Rejected) as caught:
        ledger.check(inv, head, entries)
    return caught.exception


class TemporalReconciliation(unittest.TestCase):
    """The pinned ledger meets the historical diagnostics: 41 unsupported translator requests in 33 models."""

    def setUp(self) -> None:
        self.entries = committed("pinned")[1]
        self.history = temporal.read_historical()
        self.rows = temporal.read_rows(HERE / "snapshots/pinned.temporal.jsonl")

    def reconcile(self, entries=None, history=None, rows=None):
        return temporal.reconcile(self.entries if entries is None else entries,
                                  self.history if history is None else history,
                                  self.rows if rows is None else rows)

    def test_reconciles(self) -> None:
        result = self.reconcile()
        self.assertEqual((result["unsupported_translator"], result["models"], result["temporal"]), (41, 33, 151))

    def test_a_lost_diagnostic_is_refused(self) -> None:
        with self.assertRaisesRegex(LedgerError, "no historical diagnostic"):
            self.reconcile(history=self.history[1:])

    def test_an_extra_diagnostic_is_refused(self) -> None:
        extra = temporal.Diagnostic("specs/none.spock nothing", "State::nothing", "established", None)
        with self.assertRaisesRegex(LedgerError, "no ledger occurrence"):
            self.reconcile(history=self.history + [extra])

    def test_a_dropped_occurrence_is_refused(self) -> None:
        first = next(i for i, e in enumerate(self.entries) if e.occurrence.kind is Kind.PROPERTIES)
        with self.assertRaisesRegex(LedgerError, "ledger has 150"):
            self.reconcile(entries=self.entries[:first] + self.entries[first + 1:])

    def test_a_relabelled_translator_failure_is_refused(self) -> None:
        i = next(i for i, d in enumerate(self.history) if d.translator_unsupported)
        history = list(self.history)
        history[i] = replace(history[i], cli="established", error=None)
        with self.assertRaisesRegex(LedgerError, "historical outcomes differ"):
            self.reconcile(history=history)

    def test_a_translator_failure_recast_as_another_unsupported_reason_is_refused(self) -> None:
        i = next(i for i, d in enumerate(self.history) if d.translator_unsupported)
        history = list(self.history)
        history[i] = replace(history[i], cli="unsupported:shape", error=None)
        with self.assertRaisesRegex(LedgerError, "not 41 across 33"):
            self.reconcile(history=history)

    def test_an_exchanged_diagnostic_is_refused(self) -> None:
        history = list(self.history)
        history[0] = replace(history[0], name="State::nowhere")
        with self.assertRaisesRegex(LedgerError, "no historical diagnostic"):
            self.reconcile(history=history)

    def test_diagnostics_swapped_between_two_occurrences_are_refused(self) -> None:
        # Same totals, same names: only the per-occurrence pairing differs.
        i = next(i for i, d in enumerate(self.history) if d.translator_unsupported)
        j = next(j for j, d in enumerate(self.history) if d.outcome == "established")
        history = list(self.history)
        history[i] = replace(history[i], cli=self.history[j].cli, error=self.history[j].error)
        history[j] = replace(history[j], cli=self.history[i].cli, error=self.history[i].error)
        with self.assertRaisesRegex(LedgerError, "per-occurrence diagnostics differ"):
            self.reconcile(history=history)
        rows = list(self.rows)
        k = next(k for k, r in enumerate(rows) if r.cli == "established")
        l = next(l for l, r in enumerate(rows) if r.error is not None)
        rows[k], rows[l] = (replace(rows[k], cli=rows[l].cli, error=rows[l].error),
                            replace(rows[l], cli=rows[k].cli, error=rows[k].error))
        with self.assertRaisesRegex(LedgerError, "per-occurrence diagnostics differ"):
            self.reconcile(rows=rows)

    def test_a_temporal_occurrence_outside_the_temporal_family_is_refused(self) -> None:
        entries = [replace(e, disposition=Disposition(Class.OUT_OF_SCOPE, family=Kind.STEP_PROPERTIES, evidence="request"))
                   if e.occurrence.kind is Kind.PROPERTIES else e for e in self.entries]
        with self.assertRaisesRegex(LedgerError, "not in the temporal family"):
            self.reconcile(entries=entries)


class Report(unittest.TestCase):
    def test_committed_reports_follow_their_inventory_and_classifier(self) -> None:
        for name in SNAPSHOTS:
            with tempfile.TemporaryDirectory() as tmp:
                out = Path(tmp) / "r.json"
                out.write_text(json.dumps(report.report(BASELINE / f"{name}.json", HERE / "snapshots" / f"{name}.sites.jsonl"),
                                          indent=1, sort_keys=True) + "\n")
                self.assertEqual(out.read_text(), (HERE / "snapshots" / f"{name}.report.json").read_text())

    def test_ledger_and_report_count_identities_from_one_source(self) -> None:
        """The classifier output alone says which identities are in scope; both files must agree with it."""
        for name in SNAPSHOTS:
            inv = inventory(name)
            sites = ledger.read_sites(HERE / "snapshots" / f"{name}.sites.jsonl")
            data = json.loads((HERE / "snapshots" / f"{name}.report.json").read_text())
            admitted = {i.key for i in inv.identities if sites[i.key].in_scope}
            with_finite = {i.key for i in inv.identities
                           if any(parse_request(r)[0] in FINITE for r in i.requests)}
            entries = committed(name)[1]
            ledger_admitted = {e.occurrence.identity for e in entries
                               if e.disposition.cls in (Class.ADMITTED, Class.CERTIFIED)}
            ledger_refused = {e.occurrence.identity for e in entries if e.disposition.cls is Class.REFUSED}
            self.assertEqual(ledger_admitted, admitted & with_finite)
            self.assertEqual(ledger_refused, with_finite - admitted)
            self.assertEqual(data["admitted_identities"], len(admitted))
            self.assertEqual(sum(data["first_refusal"].values()), len(inv.identities) - len(admitted))
            self.assertEqual(data["inheritance"]["based"], sum(1 for i in inv.identities if i.base_chain))
            self.assertEqual(data["stateless"]["no_requests"], sum(1 for i in inv.identities if not i.requests))
            consts = sum(1 for i in inv.identities for r in sites[i.key].refusals if r.kind is RefusalKind.CONST_VALUE)
            self.assertEqual(data["deferred_constant_initializers"]["sites"], consts)
            self.assertEqual(data["deferred_constant_initializers"]["identities"], len({
                i.key for i in inv.identities if any(r.kind is RefusalKind.CONST_VALUE for r in sites[i.key].refusals)}))
            self.assertEqual(data["identities"], ANCHORS[name].identities)

    def test_every_constant_refusal_is_kept_with_its_declaration_and_rule(self) -> None:
        data = json.loads((HERE / "snapshots/pinned.report.json").read_text())["deferred_constant_initializers"]
        self.assertEqual(sum(d["sites"] for d in data["by_declaration"]), data["sites"])
        self.assertEqual(sum(data["by_rule"].values()), data["sites"])
        self.assertTrue(all(d["declaration"] and d["rule"] for d in data["by_declaration"]))


class Regenerates(unittest.TestCase):
    def test_committed_ledger_is_what_the_committed_sites_produce(self) -> None:
        for name in SNAPSHOTS:
            inv = inventory(name)
            entries = ledger.build(inv, ledger.read_sites(HERE / "snapshots" / f"{name}.sites.jsonl"))
            lines = [json.dumps(ledger.header(inv, entries), sort_keys=True)] + [json.dumps(e.to_json(), sort_keys=True) for e in entries]
            self.assertEqual("\n".join(lines) + "\n", (HERE / "snapshots" / f"{name}.ledger.jsonl").read_text())


if __name__ == "__main__":
    unittest.main()
