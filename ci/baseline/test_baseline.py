"""Tool-free tests of the #586 inventory and row aggregation."""

from dataclasses import replace
import json
from pathlib import Path
import sys
import tempfile
import unittest

import inventory
from inventory import GraphFile, Identity, Inventory, InventoryError, Setting
import rows
import run
from rows import Outcome, RowError, RunPath, Status, Verdict


def path(*names: str) -> dict:
    return {"kind": {"Path": {"segments": [{"text": n} for n in names]}}}


def seq(*items: dict) -> dict:
    return {"kind": {"Seq": list(items)}}


def setting(key: str, value: dict) -> dict:
    return {"Set": {"key": {"text": key}, "value": value}}


def model(name: str, entries: list[dict], base: str | None = None) -> dict:
    return {"Model": {"name": {"text": name}, "base": None if base is None else {"text": base},
                      "entries": entries}}


def graph(entry: str, items: list[dict], models: list[str], imports: tuple[str, ...] = ()) -> dict:
    uses = [{"Use": {"module": {"dirs": [], "file": {"text": m}}}} for m in imports]
    files = [{"path": entry, "module": Path(entry).stem, "ast": {"items": uses + items}}]
    files += [{"path": f"{m}.spock", "module": m, "ast": {"items": []}} for m in imports]
    return {"entry": entry, "files": files, "models": models}


BASE = model("fixed", [setting("init", path("S", "init")), setting("next", path("S", "next")),
                       setting("invariants", seq(path("S", "a"), path("S", "b"))),
                       {"Const": {"name": {"text": "N"}, "value": {"kind": {"Int": 3}}}}])
BUG = model("bug", [{"Const": {"name": {"text": "N"}, "value": {"kind": {"Int": 2}}}},
                    setting("invariants", seq(path("S", "c"))),
                    setting("properties", seq(path("S", "live")))], base="fixed")


class Identities(unittest.TestCase):
    def identities(self, g: dict, sources: dict[str, bytes]) -> list[Identity]:
        with tempfile.TemporaryDirectory() as tmp:
            for name, data in sources.items():
                (Path(tmp) / name).write_bytes(data)
            return inventory.identities_of(g, Path(tmp))

    def test_base_settings_are_replaced_in_place_and_requests_keep_order(self):
        fixed, bug = self.identities(graph("m.spock", [BASE, BUG], ["fixed", "bug"], ("lib",)),
                                     {"m.spock": b"m", "lib.spock": b"lib"})
        self.assertEqual(fixed.requests, ("invariants[0]:S::a", "invariants[1]:S::b"))
        self.assertEqual(bug.base_chain, ("fixed",))
        self.assertEqual([(s.name, s.value, s.origin) for s in bug.settings],
                         [("init", "S::init", "fixed"), ("next", "S::next", "fixed"),
                          ("invariants", "[S::c]", "bug"), ("N", "2", "bug"), ("properties", "[S::live]", "bug")])
        self.assertEqual(bug.requests, ("invariants[0]:S::c", "properties[0]:S::live"))
        self.assertEqual([(f.path, f.imports) for f in bug.graph], [("m.spock", ("lib",)), ("lib.spock", ())])

    def test_imported_bytes_change_the_source_digest(self):
        g = graph("m.spock", [BASE], ["fixed"], ("lib",))
        one, = self.identities(g, {"m.spock": b"m", "lib.spock": b"lib"})
        two, = self.identities(g, {"m.spock": b"m", "lib.spock": b"lib changed"})
        self.assertNotEqual(one.source_sha256, two.source_sha256)

    def test_cyclic_base_is_refused(self):
        loop = [model("a", [], base="b"), model("b", [], base="a")]
        with self.assertRaisesRegex(InventoryError, "cyclic"):
            self.identities(graph("m.spock", loop, ["a"]), {"m.spock": b"m"})

    def test_missing_base_is_refused(self):
        with self.assertRaisesRegex(InventoryError, "unknown model or base"):
            self.identities(graph("m.spock", [BUG], ["bug"]), {"m.spock": b"m"})


def snapshot(name: str, revision: str, identities: list[Identity]) -> Inventory:
    return Inventory(name, revision, "d" * 64, tuple(sorted({i.entry for i in identities})), tuple(identities))


def ident(entry: str, model_name: str, source: str, requests: tuple[str, ...] = ("invariants[0]:S::a",)) -> Identity:
    files = (GraphFile(entry, Path(entry).stem, source, ()),)
    settings = (Setting("Set", "invariants", "[S::a]", ("S::a",), model_name),)
    return Identity(entry, model_name, (), settings, requests, files, source)


PINNED = snapshot("pinned", "a" * 40, [ident("x.spock", "m", "1" * 64), ident("y.spock", "m", "2" * 64)])
CURRENT = snapshot("current", "b" * 40, [ident("x.spock", "m", "9" * 64), ident("y.spock", "m", "2" * 64),
                                         ident("z.spock", "m", "3" * 64)])


def row_of(inv: Inventory, key: str, path: RunPath) -> rows.Row:
    return next(r for r in rows.unrun(inv) if r.identity == key and r.path is path)


class Aggregation(unittest.TestCase):
    def test_every_identity_and_path_unrun_reconciles(self):
        result = rows.aggregate(PINNED, rows.unrun(PINNED))
        self.assertEqual(set(result["paths"]), {"rust", "certified_run", "certify"})
        for path in result["paths"].values():
            self.assertEqual(path["outcomes"], {"unrun": 2})
            self.assertEqual(path["requests"], {"invariants:unrun": 2})
            self.assertEqual(path["answers"], {})

    def test_missing_path_row_fails(self):
        some = [r for r in rows.unrun(PINNED) if not (r.identity == "y.spock m" and r.path is RunPath.CERTIFY)]
        with self.assertRaisesRegex(RowError, "missing rows: \\['y.spock m certify'\\]"):
            rows.aggregate(PINNED, some)

    def test_duplicate_row_fails(self):
        some = rows.unrun(PINNED)
        with self.assertRaisesRegex(RowError, "duplicate rows"):
            rows.aggregate(PINNED, some + some[:1])

    def test_rows_of_another_snapshot_fail_even_with_unchanged_sources(self):
        # y.spock m has the same bytes in both snapshots. Its current rows still cannot
        # complete the pinned accounting.
        mixed = [r for r in rows.unrun(PINNED) if r.identity == "x.spock m"]
        mixed += [r for r in rows.unrun(CURRENT) if r.identity == "y.spock m"]
        with self.assertRaisesRegex(RowError, "belongs to snapshot current"):
            rows.aggregate(PINNED, mixed)

    def test_receipt_for_changed_sources_fails(self):
        stale = [replace(r, source_sha256="1" * 64) if r.identity == "x.spock m" else r
                 for r in rows.unrun(CURRENT)]
        with self.assertRaisesRegex(RowError, "other sources"):
            rows.aggregate(CURRENT, stale)

    def test_request_accounting_must_match(self):
        short = [replace(r, requests={}) if r.identity == "x.spock m" else r for r in rows.unrun(PINNED)]
        with self.assertRaisesRegex(RowError, "request accounting"):
            rows.aggregate(PINNED, short)

    def test_failing_check_is_a_request_or_mandatory(self):
        def violated(failing: str) -> list[rows.Row]:
            return [replace(r, outcome=Outcome.ORDINARY_RUST, verdict=Verdict.VIOLATION, failing_request=failing)
                    if r.identity == "x.spock m" and r.path is RunPath.RUST else r for r in rows.unrun(PINNED)]
        rows.aggregate(PINNED, violated("invariants[0]:S::a"))
        rows.aggregate(PINNED, violated("mandatory:deadlock"))
        with self.assertRaisesRegex(RowError, "neither a request nor mandatory"):
            rows.aggregate(PINNED, violated("invariants[0]:S::b"))

    def test_answers_are_counted_by_path_class_and_verdict(self):
        base = rows.unrun(PINNED)
        changed = {("x.spock m", RunPath.CERTIFY): dict(outcome=Outcome.PROOF_ONLY, verdict=Verdict.SAFE,
                                                         requests={"invariants[0]:S::a": Status.ESTABLISHED}),
                   ("y.spock m", RunPath.RUST): dict(outcome=Outcome.ORDINARY_RUST, verdict=Verdict.VIOLATION,
                                                      failing_request="invariants[0]:S::a",
                                                      requests={"invariants[0]:S::a": Status.REFUTED})}
        answered = [replace(r, **changed.get((r.identity, r.path), {})) for r in base]
        result = rows.aggregate(PINNED, [rows.parse(r.to_json()) for r in answered])
        self.assertEqual(result["paths"]["certify"]["answers"], {"proof_only:safe": 1})
        self.assertEqual(result["paths"]["rust"]["answers"], {"ordinary_rust:violation": 1})
        self.assertEqual(result["paths"]["certify"]["requests"], {"invariants:established": 1, "invariants:unrun": 1})


class Parsing(unittest.TestCase):
    def row(self, run_path: RunPath = RunPath.CERTIFY, **change) -> dict:
        return {**row_of(PINNED, "x.spock m", run_path).to_json(), **change}

    def test_answer_without_verdict_is_rejected(self):
        with self.assertRaisesRegex(RowError, "verdict"):
            rows.parse(self.row(outcome="proof_only"))

    def test_refusal_with_verdict_is_rejected(self):
        with self.assertRaisesRegex(RowError, "verdict"):
            rows.parse(self.row(outcome="unsupported", verdict="safe"))

    def test_violation_names_its_request(self):
        with self.assertRaisesRegex(RowError, "failing request"):
            rows.parse(self.row(RunPath.RUST, outcome="ordinary_rust", verdict="violation"))

    def test_a_path_gives_only_its_own_answer(self):
        with self.assertRaisesRegex(RowError, "cannot answer"):
            rows.parse(self.row(RunPath.RUST, outcome="proof_only", verdict="safe"))
        with self.assertRaisesRegex(RowError, "cannot answer"):
            rows.parse(self.row(RunPath.CERTIFY, outcome="ordinary_rust", verdict="safe"))

    def test_no_request_is_established_without_an_answer(self):
        with self.assertRaisesRegex(RowError, "cannot establish"):
            rows.parse(self.row(outcome="unsupported", requests={"invariants[0]:S::a": "established"}))

    def test_unknown_outcome_and_fields_are_rejected(self):
        with self.assertRaisesRegex(RowError, "malformed"):
            rows.parse(self.row(outcome="probably_safe"))
        with self.assertRaisesRegex(RowError, "malformed"):
            rows.parse(self.row(path="guess"))
        with self.assertRaisesRegex(RowError, "fields differ"):
            rows.parse(self.row(extra=1))


class Changes(unittest.TestCase):
    def test_additions_removals_and_source_changes(self):
        result = inventory.changes(PINNED, CURRENT)
        self.assertEqual(result["added"], ["z.spock m"])
        self.assertEqual(result["removed"], [])
        self.assertEqual([c["identity"] for c in result["source_changed"]], ["x.spock m"])
        self.assertEqual(result["unchanged"], 1)

    def test_tampered_inventory_is_refused(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "inv.json"
            data = PINNED.to_json()
            data["identities"][0]["model"] = "other"
            target.write_text(json.dumps(data))
            with self.assertRaisesRegex(InventoryError, "own digest"):
                inventory.load(target)

    def test_round_trip_keeps_the_digest(self):
        with tempfile.TemporaryDirectory() as tmp:
            target = Path(tmp) / "inv.json"
            target.write_text(json.dumps(CURRENT.to_json()))
            self.assertEqual(inventory.load(target), CURRENT)


class RustScoring(unittest.TestCase):
    """The mapping from `spock check --json` outcomes onto rows."""

    IDENTITY = ident("x.spock", "m", "1" * 64,
                     ("assumptions[0]:enough", "invariants[0]:S::a", "properties[0]:S::live"))

    def score(self, outcome: dict, timed_out: bool = False, code: int = 0, **report) -> tuple:
        line = json.dumps({"model": "m", "outcome": outcome, **report}).encode()
        return run.score_rust(self.IDENTITY, {"timed_out": timed_out, "exit": code}, line)

    def test_safe_establishes_all_but_unchecked(self):
        outcome, verdict, failing, requests, _ = self.score({"kind": "ok"}, unchecked=["S::live"], distinct=3)
        self.assertEqual((outcome, verdict, failing), (Outcome.ORDINARY_RUST, Verdict.SAFE, None))
        self.assertEqual(requests["properties[0]:S::live"], Status.NOT_CHECKED)
        self.assertEqual(requests["invariants[0]:S::a"], Status.ESTABLISHED)

    def test_safe_leaves_what_the_engine_ignores_and_unchecked_refinements_unchecked(self):
        identity = ident("x.spock", "m", "1" * 64,
                         ("inductive[0]:S::ind", "rankings[0]:ast:00", "refines[0]:spec::main via S::f",
                          "invariants[0]:S::a"))
        line = json.dumps({"model": "m", "outcome": {"kind": "ok"},
                           "unchecked": ["refines spec::main via S::f: fairness"]}).encode()
        requests = run.score_rust(identity, {"timed_out": False, "exit": 0}, line)[3]
        self.assertEqual(requests, {"inductive[0]:S::ind": Status.NOT_CHECKED,
                                    "rankings[0]:ast:00": Status.NOT_CHECKED,
                                    "refines[0]:spec::main via S::f": Status.NOT_CHECKED,
                                    "invariants[0]:S::a": Status.ESTABLISHED})

    def test_an_unchecked_entry_must_name_a_request(self):
        with self.assertRaisesRegex(InventoryError, "not a request"):
            self.score({"kind": "ok"}, unchecked=["S::elsewhere"])

    def test_violation_refutes_its_request_and_leaves_the_rest_open(self):
        _, verdict, failing, requests, _ = self.score({"kind": "invariant", "name": "S::a"}, code=12)
        self.assertEqual((verdict, failing), (Verdict.VIOLATION, "invariants[0]:S::a"))
        self.assertEqual(requests["assumptions[0]:enough"], Status.OPEN)

    def test_a_refinement_failure_refutes_its_refines_request(self):
        identity = ident("x.spock", "m", "1" * 64, ("refines[0]:spec::main via S::as_spec",))
        line = json.dumps({"model": "m", "outcome": {"kind": "step_property",
                                                     "name": "refines spec::main via S::as_spec"}}).encode()
        scored = run.score_rust(identity, {"timed_out": False, "exit": 13}, line)
        self.assertEqual(scored[2], "refines[0]:spec::main via S::as_spec")

    def test_typing_deadlock_and_fault_are_mandatory_failures(self):
        self.assertEqual(self.score({"kind": "invariant", "name": "S.f: 0..=1"}, code=12)[2], "mandatory:typing:S.f: 0..=1")
        self.assertEqual(self.score({"kind": "deadlock"}, code=11)[2], "mandatory:deadlock")
        self.assertEqual(self.score({"kind": "error", "cause": "undefined", "message": "x"}, code=150)[2], "mandatory:fault")

    def test_an_unmatched_named_request_fails_scoring(self):
        with self.assertRaisesRegex(InventoryError, "not a request"):
            self.score({"kind": "property", "name": "S::other"}, code=13)

    def test_budget_stops_are_resource_exhaustion(self):
        self.assertEqual(self.score({"kind": "ok"}, timed_out=True)[0], Outcome.RESOURCE_EXHAUSTED)
        limit = self.score({"kind": "error", "cause": "limit", "message": "more than 5000000 states"}, code=150)
        self.assertEqual(limit[0], Outcome.RESOURCE_EXHAUSTED)
        budget = self.score({"kind": "error", "cause": "budget",
                             "message": "stopped after 5096929 distinct states (limit 5000000)"}, code=20)
        self.assertEqual(budget[0], Outcome.RESOURCE_EXHAUSTED)

    def test_an_unbounded_proof_is_safe_only_when_proved(self):
        self.assertEqual(self.score({"kind": "proved"}, obligations=3)[1], Verdict.SAFE)
        failed = self.score({"kind": "failed"}, code=12, obligations=3, failed=1,
                            failures=[{"kind": "well_defined", "label": "x", "reachability": None}])
        self.assertEqual(failed[0], Outcome.OPEN_OBLIGATION)
        with self.assertRaisesRegex(InventoryError, "reachable proof failure"):
            self.score({"kind": "failed"}, code=12, obligations=1,
                       failures=[{"kind": "invariant", "label": "x", "reachability": {"kind": "reachable", "steps": 1}}])

    def test_no_report_is_a_load_failure(self):
        outcome = run.score_rust(self.IDENTITY, {"timed_out": False, "exit": 2}, b"")[0]
        self.assertEqual(outcome, Outcome.LOAD_FAILURE)


if __name__ == "__main__":
    if sys.version_info < (3, 10):
        sys.exit("needs Python 3.10 or later; set PYTHON")
    unittest.main()
