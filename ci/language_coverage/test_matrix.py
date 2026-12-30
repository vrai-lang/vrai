"""Negative controls on actual pilot records. No proof runner required."""
from contextlib import chdir
from copy import deepcopy
from hashlib import sha256
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cases import BIN, CLI, HERE
from expansion import BASELINE, CANDIDATES, PAIRS, SOURCES, files
from inventory import fingerprints, inventory, load_catalog, symbols, variants
from history import comparison, gaps, snapshot
from hosted import affected, check_selected_candidates
from report import render, source_line
from run import digest
from test_candidates import controls
from test_decl_evidence import DeclarationEvidence
from test_excluded_scope import ExcludedScope
from test_grades import GradeControls
from test_past_prefix import PastPrefix
from test_rank_evidence import RankEvidence
from test_retry_scope import RetryScope
from validate import ALL, CORPUS, evaluate, outcome, read_evidence, snapshot_cases


class Controls(unittest.TestCase):
    def setUp(self):
        self.data = read_evidence()
        self.cases = self.data["cases"]
        self.entries = (HERE / "catalog.tsv").read_text()

    def test_function_pointer_in_enum(self):
        source = "pub enum Call { Apply(fn(A, B) -> C, D), Stop }"
        self.assertEqual(list(variants(source)), ["Call.Apply", "Call.Stop"])

    def test_boolean_process_counts(self):
        for key in ("audit", "replay"):
            data = read_evidence()
            data["cases"]["option.present"][0]["attempts"][0][key] = True
            with self.subTest(key=key), self.assertRaisesRegex(ValueError, "audit"):
                evaluate(data)

    def test_disagreement_before_limit(self):
        case = self.cases["constraint.edge"][1]
        reason = "Rust disagrees at state limit"
        case["answer"][1]["result"]["reason"] = reason
        case["attempts"][0]["reason"] = reason
        with self.assertRaisesRegex(ValueError, "disagree"):
            evaluate(self.data)

    def test_excluded_successor_requires_the_ordinary_trace(self):
        case = self.cases["constraint.edge"][1]
        status = "refuted-at-excluded-successor"
        attempt = case["attempts"][0]
        claim = "ExcludedStatementV11.Claim"
        proof = dict(trace=[dict(n=i) for i in range(4)], constraints=[["constraints", 2]], invariant=0)
        attempt.update(status=status, statement=claim, reason="-", route="excluded_successor", audit=1, replay=1)
        case["attempts"] = [attempt]
        case["answer"][0] = 1
        case["answer"][1]["result"] = dict(
            status=status, engine="finite", semantics="v1.1", states=4,
            failure=dict(excludedInvariant=dict(index=0)), excluded_successor=proof,
            scope=dict(constraints=proof["constraints"], omitted=[], pending=[]),
            receipt=dict(request=attempt["request"], statement=claim, excluded_successor=proof))
        self.assertEqual(evaluate(self.data)["constraint.edge"][0], "checked")
        # A consistent receipt and result for the wrong trace still fail parity.
        proof["trace"][2]["n"] = 1
        with self.assertRaisesRegex(ValueError, "wrong excluded edge"):
            evaluate(self.data)

    def test_other_hidden_reason_is_unknown(self):
        case = self.cases["constraint.edge"][1]
        reason = "hidden: missing action"
        case["answer"][1]["result"]["reason"] = reason
        case["attempts"][0]["reason"] = reason
        self.assertEqual(evaluate(self.data)["constraint.edge"][0], "unknown")

    def test_unmapped_rust_variant(self):
        added = ["ir." + v for v in variants("pub enum Temporal { New(Box<Self>), }")]
        with self.assertRaisesRegex(ValueError, "Temporal.New"):
            load_catalog(self.entries, [*symbols(), *added])

    def test_dropped_or_duplicate_row(self):
        row = next(line for line in self.entries.splitlines(True) if "option.present" in line)
        with self.assertRaisesRegex(ValueError, "unmapped"):
            load_catalog(self.entries.replace(row, ""), list(symbols()))
        with self.assertRaisesRegex(ValueError, "duplicate row"):
            load_catalog(self.entries + row, list(symbols()))

    def test_same_enum_merge(self):
        row = next(line for line in self.entries.splitlines(True) if "ir.BinOp.Mul" in line)
        merged = self.entries.replace(row, "").replace("ir.BinOp.Div", "ir.BinOp.Div ir.BinOp.Mul ast.BinaryOp.Mul")
        with self.assertRaisesRegex(ValueError, "merged variants"):
            load_catalog(merged, list(symbols()))

    def test_unrelated_refutation(self):
        self.cases["option.present"][1]["answer"][1]["result"]["failure"] = "deadlock"
        with self.assertRaisesRegex(ValueError, "wrong failure"):
            evaluate(self.data)

    def test_omitted_target_claimed_as_success(self):
        result = self.cases["branch.recover"][0]["answer"][1]["result"]
        result["branching"]["properties"][0]["open"] = True
        with self.assertRaisesRegex(ValueError, "open target"):
            evaluate(self.data)

    def test_refuted_fair_moves_needs_its_loop(self):
        entry, model = ALL["fair.moves"][1]

        def check(mutate=lambda case, result: None):
            case = deepcopy(FAIR_MOVES_REFUTED)
            mutate(case, case["answer"][1]["result"])
            return outcome("fair.moves", case, entry, model, True)

        self.assertEqual(check(), ("checked", ""))
        mutations = [
            ("audit mismatch", lambda c, r: c["attempts"][0].update(route="whole")),
            ("audit mismatch", lambda c, r: c["attempts"][0].update(audit=0)),
            ("audit mismatch", lambda c, r: c["attempts"][0].update(statement="SourceStatementV11.Claim")),
            ("wrong counterexample loop", lambda c, r: r["behavior"]["lasso"].update(back=None)),
            ("wrong counterexample loop", lambda c, r: r["behavior"]["lasso"]["states"].reverse()),
            ("wrong Rust loop", lambda c, r: c["stock"][1].update(back_to=None)),
        ]
        for message, mutate in mutations:
            with self.subTest(message=message), self.assertRaisesRegex(ValueError, message):
                check(mutate)

    def test_stale_or_swapped(self):
        self.data["revision"] = "0" * 40
        with self.assertRaisesRegex(ValueError, "stale run"):
            evaluate(self.data)
        self.data = read_evidence()
        self.data["cases"]["chance.retry"].reverse()
        with self.assertRaisesRegex(ValueError, "wrong command"):
            evaluate(self.data)

    def test_budget_cannot_be_promoted(self):
        case = self.cases["option.present"][0]
        case["attempts"][-1].update(status="unverified", reason="resource timeout")
        with self.assertRaisesRegex(ValueError, "audit"):
            evaluate(self.data)

    def test_optimized_python_fails_closed(self):
        proc = subprocess.run([sys.executable, "-B", "-O", HERE / "report.py"], capture_output=True)
        self.assertNotEqual(proc.returncode, 0)
        self.assertIn(b"require assertions", proc.stderr)


# The `missing` side of fair.moves as hosted run 52293701729 recorded it, with a
# checker that judges a step predicate under a binder (#1845).
FAIR_MOVES_REFUTED = {'command': ['spock/target/gate/spock',
                                  'check',
                                  'ci/language_coverage/pilot.spock',
                                  '--model',
                                  'missing'],
                      'files': {'ci/language_coverage/pilot.spock': 'b9c62d0ad5efdac8c380d6fdd990c60569900e87557d083827d626826a171fb5'},
                      'lowered': [None, None],
                      'stock': [1,
                                {'outcome': {'kind': 'property', 'name': 'State::moves'},
                                 'unchecked': [],
                                 'trace': [{'action': None, 'args': [], 'state': {'n': 0}},
                                           {'action': 'State::jump', 'args': [], 'state': {'n': 2}}],
                                 'back_to': 0}],
                      'answer': [1,
                                 {'experimental': True,
                                  'model': 'missing',
                                  'profile': ['experimental-ghost-carriers',
                                              'experimental-generic-functions',
                                              'experimental-struct-lets'],
                                  'result': {'behavior': {'fairness': [{'index': 0,
                                                                        'names': [],
                                                                        'position': 2,
                                                                        'strong': False,
                                                                        'values': []}],
                                                          'lasso': {'back': 0, 'states': [{'n': 0}, {'n': 2}]},
                                                          'properties': [{'index': 0,
                                                                          'open': False,
                                                                          'position': 3,
                                                                          'standing': 'selected'}],
                                                          'request': '4e36aa70288d508903bd121b52f1c7e290da872e4f7df87ce077921024abfb67',
                                                          'requests': [],
                                                          'vacant': [],
                                                          'views': []},
                                             'engine': 'finite',
                                             'failure': {'propertyFalse': {'index': 0, 'position': 3}},
                                             'receipt': {'request': '4e36aa70288d508903bd121b52f1c7e290da872e4f7df87ce077921024abfb67',
                                                         'statement': 'BehaviorStatementV11.Claim'},
                                             'scope': {'constraints': [], 'omitted': [], 'pending': []},
                                             'semantics': 'v1.1',
                                             'states': 2,
                                             'status': 'refuted'},
                                  'unsigned': True}],
                      'attempts': [{'model': 'missing',
                                    'request': '4e36aa70288d508903bd121b52f1c7e290da872e4f7df87ce077921024abfb67',
                                    'status': 'refuted',
                                    'statement': 'BehaviorStatementV11.Claim',
                                    'reason': '-',
                                    'route': 'lasso',
                                    'audit': 1,
                                    'replay': 1}]}


class Refresh(unittest.TestCase):
    def test_inventory_refresh_without_measurement(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(HERE, root / HERE)
            shutil.copytree(PAIRS, root / PAIRS)
            for line in (HERE / "sources.sha256").read_text().splitlines():
                source = Path(line.split()[1])
                (root / source).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(source, root / source)
            (root / "spock/examples").symlink_to(Path("spock/examples").resolve())
            with chdir(root):
                with Path("spock/crates/spock_types/src/lower.rs").open("a") as f:
                    f.write("\n// implementation change\n")
                with self.assertRaisesRegex(ValueError, "source drift"):
                    render(snapshot())
                (HERE / "sources.sha256").write_text(fingerprints())
                data = snapshot()
                evaluate(data, data["revision"], snapshot_cases(data))
                data["run"] = "0" * 32
                with self.assertRaisesRegex(ValueError, "stale harness"):
                    evaluate(data, data["revision"], snapshot_cases(data))
                catalog = HERE / "catalog.tsv"
                with catalog.open("a") as f:
                    f.write("Interactions\tnew.untested\tUntested interaction\t-\n")
                (HERE / "version.txt").write_text(f"3 {digest(catalog)} Add interaction\n")
                body = render(snapshot())
                self.assertIn("new.untested", body)
                self.assertIn("Inventory v3", body)

    def test_inventory_only_selects_nothing(self):
        for name in ("sources.sha256", "catalog.tsv", "version.txt"):
            with self.subTest(name=name):
                self.assertEqual(affected([str(HERE / name)]), [])

    def test_fixture_refresh_does_not_depend_on_snapshot_gate(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(HERE, root / HERE)
            shutil.copytree(PAIRS, root / PAIRS)
            (root / "spock").symlink_to(Path("spock").resolve())
            (root / "formal").symlink_to(Path("formal").resolve())
            bound = HERE / "bounds.spock"
            with chdir(root):
                with bound.open("a") as f:
                    f.write("\n// updated import\n")
                with self.assertRaisesRegex(ValueError, "stale source"):
                    render(snapshot())
                self.assertEqual(affected([str(bound)]), ["UseImports.Path"])
                output = root / "selection"
                subprocess.run([sys.executable, "-B", HERE / "hosted.py", "select"], check=True,
                               env=dict(os.environ, GITHUB_EVENT_NAME="workflow_dispatch",
                                        GITHUB_OUTPUT=str(output)))
                self.assertEqual(json.loads(output.read_text().removeprefix("rows=")), list(ALL))
        workflow = Path(".github/workflows/language-coverage.yml").read_text()
        before, measure = workflow.split("\n  measure:\n")
        selector = before.split("\n  select:\n")[-1]
        self.assertIn("just -f hosted.just select", selector)
        self.assertNotIn("just check", selector)
        self.assertNotIn("needs:", selector)
        self.assertIn("    needs: select\n", measure)
        self.assertIn("just check", before)

    def test_changed_import_runs_consumers_only(self):
        self.assertEqual(affected([str(HERE / "bounds.spock")]), ["UseImports.Path"])
        self.assertEqual(affected([str(HERE / "visits.spock")]), ["fair.visits", "constrained.fair.visits"])
        self.assertEqual(affected([str(HERE / "run.py")]), list(ALL))
        self.assertEqual(affected(["spock/examples/retry_delivery.spock", str(HERE / "README.md")]), [])

    def test_transitive_and_shared_imports_select_their_consumers(self):
        self.assertEqual(affected([str(HERE / "bridge.spock")]), ["transitive-import"])
        self.assertCountEqual(affected([str(HERE / "limits.spock")]), [
            "Item.Use", "UseImports.Glob", "UseImports.List", "renamed-module", "transitive-import",
        ])

    def test_a_borrowed_fixture_selects_its_pairs_only(self):
        self.assertEqual(affected([str(PAIRS / "first/head.spock")]), ["Builtin.Head"])
        self.assertCountEqual(affected([str(PAIRS / "middle/sequence.spock")]), [
            "Builtin.Slice", "Builtin.Tail", "seq.is_empty", "seq.len", "seq.update",
        ])
        self.assertEqual(affected([str(PAIRS / "first/probe.py")]), [])
        self.assertCountEqual(affected([str(PAIRS / "last/continuation.spock")]),
                              ["BranchOp.PossiblyFair", "bounded.possibly_fair"])

    def test_hidden_pair(self):
        pair = []
        for code, (entry, model) in enumerate(ALL["setting.hidden"]):
            request = sha256(model.encode()).hexdigest()
            statement = "SourceStatementV11.Claim"
            trace = dict(hidden=dict(position=4, names=["send"]), inputs=None, environment=None, log=None,
                         owners=[["State::send", "environment"], ["State::reset", "test"], ["State::line", "test"]],
                         evidence="declaration only")
            receipt = dict(request=request, statement=statement, trace=deepcopy(trace))
            result = dict(semantics="v1.1", hidden=deepcopy(trace["hidden"]), trace=trace, receipt=receipt)
            if code:
                result.update(engine="finite", status="refuted", states=2, failure=dict(predicateFalse=dict(slot=0)),
                              scope=dict(omitted=[], pending=[], constraints=[]))
                stock = dict(outcome=dict(kind="invariant", name="State::small"), unchecked=[],
                             trace=[dict(state=dict(n=0)), dict(action="State::send", state=dict(n=2))])
            else:
                result.update(engine="induction", status="verified-full")
                receipt["invariants"] = "proposed"
                stock = dict(outcome=dict(kind="ok"), unchecked=[], trace=[])
            record = dict(model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True, result=result)
            attempt = dict(model=model, request=request, statement=statement, status=result["status"],
                           reason="-", route="spans" if code else "proposed", audit=1, replay=1)
            pair.append(dict(command=[BIN, "check", entry, "--model", model], files={entry: digest(entry)},
                             lowered=[None, None], stock=[code, stock], answer=[code, record], attempts=[attempt]))
        controls({"setting.hidden": pair})

    def test_fair_reach_pairs(self):
        # Synthetic collector records exercise the same controls as a hosted run.
        entry = str(PAIRS / "last/continuation.spock")
        cases = {}
        for key, stem, bound in (("BranchOp.PossiblyFair", "extendible", "unbounded"),
                                 ("bounded.possibly_fair", "prompt", {"within": 1})):
            pair = ((entry, stem + "_ok"), (entry, stem + "_bad"))
            self.assertEqual(ALL[key], pair)
            cases[key] = []
            for code, (_, model) in enumerate(pair):
                request = sha256(model.encode()).hexdigest()
                status = "refuted" if code else "verified-full"
                statement = "FairReachStatementV11.Claim"
                proof = dict(property=dict(position=4, index=0), bound=bound, strong=[False],
                             settings=[["fairness", 2], ["properties", 4]], holds=not code)
                receipt = dict(request=request, statement=statement, fair_reach=deepcopy(proof))
                result = dict(semantics="v1.1", engine="induction", status=status, receipt=receipt, fair_reach=proof)
                stock = dict(outcome=dict(kind="ok"), unchecked=[], trace=[])
                if code:
                    result.update(states=1, failure=dict(propertyFalse=dict(position=4, index=0)),
                                  scope=dict(omitted=[], pending=[], constraints=[]))
                    stock.update(outcome=dict(kind="property", name="State::" + stem), trace=[dict(state=dict(n=0))])
                record = dict(model=model, profile=CORPUS["PROFILE"], unsigned=True, experimental=True, result=result)
                attempt = dict(model=model, request=request, statement=statement, status=status,
                               reason="-", route="fair_reach", audit=1, replay=1)
                cases[key].append(dict(command=[BIN, "check", entry, "--model", model], files={entry: digest(entry)},
                                       lowered=[None, None], stock=[code, stock], answer=[code, record], attempts=[attempt]))
        # Exercise hosted receipt swaps in both directions across claim families.
        saved = json.loads((PAIRS / "middle/receipts.json").read_text())
        target = "ModelEntry.Refines"
        refinements = [saved[model] for _, model in ALL[target]]
        controls({**cases, target: refinements})

        # Even a matching request digest cannot attach a fair claim to a refinement.
        swapped = deepcopy(refinements[0])
        result = swapped["answer"][1]["result"]
        donor = cases["BranchOp.PossiblyFair"][0]["answer"][1]["result"]["receipt"]
        result["receipt"] = dict(donor, request=result["receipt"]["request"])
        with self.assertRaisesRegex(ValueError, "fair_reach receipt/result mismatch"):
            outcome(target, swapped, *ALL[target][0], False)

        for key, (good, bad) in cases.items():
            entry, model = ALL[key][1]
            with self.subTest(key=key, change="borrowed request"), self.assertRaisesRegex(ValueError, "another request"):
                other = deepcopy(bad)
                other["attempts"][0]["request"] = good["attempts"][0]["request"]
                outcome(key, other, entry, model, True)
            with self.subTest(key=key, change="wrong start"), self.assertRaisesRegex(ValueError, "wrong Rust trace"):
                other = deepcopy(bad)
                other["stock"][1]["trace"][0]["state"]["n"] = 1
                outcome(key, other, entry, model, True)
            with self.subTest(key=key, change="loop"), self.assertRaisesRegex(ValueError, "wrong Rust loop"):
                other = deepcopy(bad)
                other["stock"][1]["back_to"] = 0
                outcome(key, other, entry, model, True)

    def test_candidate_selection_and_sources(self):
        self.assertTrue(CANDIDATES.keys().isdisjoint(BASELINE))
        self.assertEqual(ALL.keys(), BASELINE.keys() | CANDIDATES.keys())
        self.assertEqual(affected([str(PAIRS / "middle/receipt_checks.py")]), list(ALL))
        self.assertEqual(affected([str(PAIRS / "first/target.spock")]), ["refinement.fair"])
        self.assertEqual(affected([str(PAIRS / "first/limit.spock")]), ["refinement.constraint"])
        self.assertCountEqual(affected([str(PAIRS / "last/schedule.spock")]),
                              ["setting.fairness", "fairness.changes", "fairness.strong"])
        self.assertCountEqual(affected([str(PAIRS / "last/paths.spock")]),
                              [k for k, item in CANDIDATES.items() if item.file == "last/paths"])
        self.assertNotEqual(ALL["Temporal.And"][0], ALL["BranchFormula.And"][0])
        self.assertEqual(ALL["Temporal.And"][0][1], ALL["BranchFormula.And"][0][1])
        paths = {path for k in CANDIDATES for entry, _ in ALL[k] for path in files(entry)}
        self.assertEqual({path: digest(path) for path in paths}, SOURCES)

    def test_supplemental_selection_uses_unregistered_catalog_entries(self):
        command = [sys.executable, "-B", HERE / "hosted.py", "experimental-supplemental", "select"]
        proc = subprocess.run(command, capture_output=True, text=True)
        self.assertEqual(proc.returncode, 0, proc.stderr)
        selected = json.loads(proc.stdout)
        catalog = inventory()
        available = {key for key, (area, _, _) in catalog.items() if area != "Excluded"} - ALL.keys()
        self.assertEqual(len(selected), 14)
        self.assertLessEqual(selected.keys(), available)
        for key, item in selected.items():
            with self.subTest(key=key):
                for good, bad in item["pairs"]:
                    self.assertNotEqual(source_line(item["entry"], good), source_line(item["entry"], bad))
        grade = str(PAIRS / "middle/deadlock.spock")
        self.assertEqual(list(json.loads(subprocess.check_output([*command, grade]))), ["expect.deadlock"])
        self.assertNotIn("expect.deadlock", affected([grade]))

    def test_supplemental_cli_keeps_external_changes_and_refuses_absolute_paths(self):
        command = [sys.executable, "-B", HERE / "hosted.py", "experimental-supplemental", "select"]
        grade = PAIRS / "middle/deadlock.spock"
        mixed = json.loads(subprocess.check_output([*command, grade, CLI / "check.py"]))
        self.assertEqual({row["producer"] for row in mixed.values()},
                         {"trace", "rank", "grade", "profile", "guard", "pattern"})
        proc = subprocess.run([*command, grade, CLI.resolve() / "check.py"], capture_output=True, text=True)
        self.assertEqual((proc.returncode, proc.stdout), (2, ""))
        self.assertIn("repository-relative", proc.stderr)

    def test_report_links_every_registered_model_to_its_declaration(self):
        for key, pair in ALL.items():
            for entry, model in pair:
                with self.subTest(key=key, model=model):
                    line = source_line(entry, model)
                    lines = Path(entry).read_text().splitlines()
                    self.assertTrue(1 <= line <= len(lines))
                    name = model.removesuffix("_laws") if key == "pure-trait-law" else model
                    self.assertTrue(lines[line - 1].startswith(f"model {name} "), lines[line - 1])

    def test_report_prefers_written_names_and_rejects_missing_declarations(self):
        with tempfile.TemporaryDirectory() as tmp:
            entry = Path(tmp) / "written.spock"
            entry.write_text("model check {}\nmodel check_laws {}\n")
            self.assertEqual(source_line(str(entry), "check_laws"), 2)
            for model in ("chec", "check_bad", "missing_laws"):
                with self.subTest(model=model), self.assertRaisesRegex(ValueError, model):
                    source_line(str(entry), model)

    def test_model_atoms_and_literal_atoms_are_independent(self):
        # Changing the model's domain changes a cardinality. Binding an atom
        # literal instead changes which value the transition stores.
        for name, key, stem in [("middle/atoms", "ModelEntry.Atoms", "single_node"),
                                ("first/atom", "ExprKind.Atom", "atom")]:
            entry = str(PAIRS / (name + ".spock"))
            with self.subTest(key=key):
                self.assertEqual(affected([entry]), [key])
                self.assertEqual(ALL[key], ((entry, stem + "_ok"), (entry, stem + "_bad")))

    def test_candidates_require_a_new_measurement(self):
        data = snapshot()
        if snapshot_cases(data) is BASELINE:
            with self.assertRaisesRegex(ValueError, "missing"):
                evaluate(data, data["revision"], ALL)
            data["run"] = "0" * 32
            with self.assertRaisesRegex(ValueError, "stale harness"):
                render(data)
            data["harness"]["expansion.py"] = digest(HERE / "expansion.py")
            with self.assertRaisesRegex(ValueError, "missing"):
                render(data)

    def test_hosted_candidate_controls_follow_selection(self):
        baseline = affected([str(HERE / "bounds.spock")])
        candidate = affected([str(PAIRS / "first/target.spock")])
        data = snapshot()
        cases = {k: data["cases"][k] for k in baseline}
        check_selected_candidates(baseline, cases)
        # Missing candidate observations must never turn off selected controls.
        for selected in (candidate, baseline + candidate, list(ALL)):
            with self.subTest(size=len(selected)), self.assertRaisesRegex(ValueError, "no candidate controls"):
                check_selected_candidates(selected, cases)

    def test_candidate_controls_require_a_candidate(self):
        baseline = snapshot()["cases"]["option.present"]
        for cases in ({}, {"option.present": baseline}):
            with self.subTest(keys=list(cases)), self.assertRaisesRegex(ValueError, "no candidate controls"):
                controls(cases)

    def test_registered_model_entry_receipts(self):
        saved = json.loads((PAIRS / "middle/receipts.json").read_text())
        cases = {k: [saved[m] for _, m in ALL[k]] for k in ("ModelEntry.Refines", "ModelEntry.Type")}
        controls(cases)

    def test_retired_ids_are_not_regressions(self):
        delta = comparison({"a": "checked", "b": "checked", "c": "partial"},
                           {"a": "partial", "c": "partial", "d": "checked"})
        self.assertEqual(delta, dict(added=["d"], retired=["b"], regressions=["a"],
                                     transitions={"a": "checked → partial"}, unchanged=1))

    def test_request_overlap(self):
        blockers = gaps(read_evidence())
        self.assertEqual(len(blockers["Omitted properties"]), 4)
        self.assertEqual(len(blockers["Omitted fairness"] & blockers["Omitted properties"]), 3)

    def test_counterexample_route_and_loop(self):
        data = snapshot()
        case = data["cases"]["constrained.fair.visits"][1]
        attempt, = case["attempts"]
        attempt["route"] = "lasso"
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            evaluate(data, data["revision"], snapshot_cases(data))
        attempt["route"] = "round"
        case["answer"][1]["result"]["confined"]["lasso"]["back"] = 1
        with self.assertRaisesRegex(ValueError, "wrong counterexample loop"):
            evaluate(data, data["revision"], snapshot_cases(data))

    def test_unfair_stutter_requires_the_audited_loop(self):
        data = snapshot()
        case = data["cases"]["fair.property"][1]
        attempt, = case["attempts"]
        attempt["route"] = "whole"
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            evaluate(data, data["revision"], snapshot_cases(data))
        attempt["route"] = "lasso"
        case["answer"][1]["result"]["behavior"]["lasso"]["states"] = [{"n": 1}]
        with self.assertRaisesRegex(ValueError, "wrong stuttering counterexample"):
            evaluate(data, data["revision"], snapshot_cases(data))

    def test_import_drift(self):
        data = snapshot()
        case = data["cases"]["UseImports.Path"][0]
        del case["files"][str(HERE / "bounds.spock")]
        with self.assertRaisesRegex(ValueError, "stale source"):
            evaluate(data, data["revision"], snapshot_cases(data))

    def test_full_and_subset_are_distinct(self):
        data = snapshot()
        rev = data["revision"]
        key = "BinaryOp.Mul"
        data["cases"] = {key: data["cases"][key]}
        self.assertEqual(list(evaluate(data, rev, [key])), [key])
        with self.assertRaisesRegex(ValueError, "missing"):
            evaluate(data, rev, ALL)
        data["cases"] = {}
        with self.assertRaisesRegex(ValueError, "missing"):
            evaluate(data, rev, [])

    def test_malformed_cost(self):
        data = snapshot()
        data["measurement"]["peak_child_kib"] = True
        with self.assertRaisesRegex(ValueError, "measurement"):
            evaluate(data, data["revision"], snapshot_cases(data))


class PairControls(unittest.TestCase):
    def run_controls(self, suite):
        # Keep the pair runners' probe and CLI imports out of the matrix process.
        paths = os.pathsep.join(map(str, (PAIRS / "last", HERE, CLI)))
        subprocess.run([sys.executable, "-B", "-m", "unittest", "-v", suite],
                       env=dict(os.environ, PYTHONPATH=paths), check=True)

    def test_rank_controls(self):
        self.run_controls("test_rank_controls.RankControls")

    def test_trace_controls(self):
        self.run_controls("test_trace_controls.TraceControls")


if __name__ == "__main__":
    unittest.main(verbosity=2)
