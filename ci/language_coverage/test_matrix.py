"""Negative controls on actual pilot records. No proof runner required."""
from contextlib import chdir
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile
import unittest

from cases import HERE
from inventory import fingerprints, load_catalog, symbols, variants
from history import comparison, gaps, snapshot
from hosted import affected
from report import render
from run import digest
from validate import ALL, evaluate, outcome, read_evidence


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

    def test_unfair_stuttering_refutation(self):
        # Replay the measured refutation on the frozen pilot's request and Rust trace.
        key = "fair.property"
        case = self.cases[key][1]
        case["answer"][0] = 1
        result = case["answer"][1]["result"]
        result["receipt"]["statement"] = "BehaviorStatementV11.Claim"
        result["scope"]["omitted"] = []
        target = dict(position=2, index=0)
        loop = dict(back=None, states=[{"n": 0}])
        result.update(status="refuted", states=1, failure=dict(propertyFalse=target),
                      behavior=dict(request=result["receipt"]["request"], requests=[], views=[],
                                    properties=[dict(target, open=False, standing="selected")],
                                    fairness=[], vacant=[], lasso=loop))
        attempt, = case["attempts"]
        attempt.update(status="refuted", statement=result["receipt"]["statement"], reason="-", route="lasso")

        def judge():
            return outcome(key, case, *ALL[key][1], broken=True)

        self.assertEqual(judge(), ("checked", ""))
        for route in ("whole", "round"):
            attempt["route"] = route
            with self.subTest(route=route), self.assertRaisesRegex(ValueError, "audit mismatch"):
                judge()
        attempt["route"] = "lasso"
        loop["states"] = [{"n": 1}]
        with self.assertRaisesRegex(ValueError, "wrong counterexample loop"):
            judge()
        loop["states"] = [{"n": 0}]
        case["stock"][1]["back_to"] = 1
        with self.assertRaisesRegex(ValueError, "wrong Rust loop"):
            judge()

    def test_omitted_target_claimed_as_success(self):
        result = self.cases["branch.recover"][0]["answer"][1]["result"]
        result["branching"]["properties"][0]["open"] = True
        with self.assertRaisesRegex(ValueError, "open target"):
            evaluate(self.data)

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


class Refresh(unittest.TestCase):
    def test_inventory_refresh_without_measurement(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            shutil.copytree(HERE, root / HERE)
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
                evaluate(data, data["revision"], ALL)
                data["run"] = "0" * 32
                with self.assertRaisesRegex(ValueError, "stale harness"):
                    evaluate(data, data["revision"], ALL)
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
            evaluate(data, data["revision"], ALL)
        attempt["route"] = "round"
        case["answer"][1]["result"]["confined"]["lasso"]["back"] = 1
        with self.assertRaisesRegex(ValueError, "wrong counterexample loop"):
            evaluate(data, data["revision"], ALL)

    def test_import_drift(self):
        data = snapshot()
        case = data["cases"]["UseImports.Path"][0]
        del case["files"][str(HERE / "bounds.spock")]
        with self.assertRaisesRegex(ValueError, "stale source"):
            evaluate(data, data["revision"], ALL)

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
            evaluate(data, data["revision"], ALL)


if __name__ == "__main__":
    unittest.main(verbosity=2)
