"""Negative controls on actual pilot records. No proof runner required."""
import subprocess
import sys
import unittest

from cases import HERE
from inventory import load_catalog, symbols, variants
from validate import evaluate, read_evidence


class Controls(unittest.TestCase):
    def setUp(self):
        self.data = read_evidence()
        self.cases = self.data["cases"]
        self.entries = (HERE / "catalog.tsv").read_text()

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


if __name__ == "__main__":
    unittest.main(verbosity=2)
