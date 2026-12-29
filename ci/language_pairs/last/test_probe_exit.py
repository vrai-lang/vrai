"""Check last-pair exits against synthetic ordinary reports and saved CLI answers."""
from contextlib import redirect_stdout
import csv
from io import StringIO
import sys
import unittest

sys.path[:0] = ["ci/language_pairs", "ci/language_coverage"]
from last import probe
from test_probe_attempts import check_last
from validate import read_evidence


class ProbeExit(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        with (probe.HERE / "pairs.tsv").open() as stream:
            cls.rows = {row["model"]: row for row in csv.DictReader(stream, delimiter="\t")}

    def ordinary(self, model, code, outcome, *, lower=None, **fields):
        stem, suffix = model.rsplit("_", 1)
        row = self.rows[stem]
        entry = str(probe.HERE / (row["file"] + ".spock"))
        stock = dict(model=model, spec=entry, outcome=outcome, **fields)
        data = dict(model=model, entry=entry, ordinary=[code, stock, ""], lower=[lower, lower])
        probe.ordinary(row, data, suffix == "bad")

    def test_expectation_exits(self):
        ok = dict(kind="ok")
        violation = dict(kind="invariant", name="State::small")
        empty = dict(kind="error", cause="empty_init")
        for model, outcome, code, matched in [
            ("success_ok", ok, 0, True),
            ("success_bad", violation, 1, False),
            ("invariant_ok", ok, 1, False),
            ("invariant_bad", violation, 0, True),
            ("empty_ok", ok, 1, False),
            ("empty_bad", empty, 0, True),
        ]:
            with self.subTest(model=model):
                self.ordinary(model, code, outcome, unchecked=[], expectation_matched=matched)
            for wrong in (1 - code, bool(code), float(code)):
                with self.subTest(model=model, exit=wrong), self.assertRaises(ValueError):
                    self.ordinary(model, wrong, outcome, unchecked=[], expectation_matched=matched)
            for flag in (not matched, int(matched)):
                with self.subTest(model=model, flag=flag), self.assertRaises(ValueError):
                    self.ordinary(model, code, outcome, unchecked=[], expectation_matched=flag)

    def test_mismatch_rejects_other_nonzero_exits(self):
        for code in (150, -9, 2):
            with self.subTest(model="invariant_ok", exit=code), self.assertRaises(ValueError):
                self.ordinary("invariant_ok", code, dict(kind="ok"), unchecked=[], expectation_matched=False)

    def test_view_requires_explicit_refusal(self):
        outcome = dict(kind="error", message="spock check doesn't check views on the full state graph")
        self.ordinary("viewed_ok", 150, outcome)
        for code in (1, 150.0):
            with self.subTest(exit=code), self.assertRaises(ValueError):
                self.ordinary("viewed_ok", code, outcome)

    def test_unbound_symbolic_exits(self):
        failure = dict(kind="step_inductive", target="State::fits", post=dict(state=dict(occupied=[0, 1])))
        for model, kind, code in [("abstract_ok", "proved", 0), ("abstract_bad", "failed", 1)]:
            fields = dict(lower="needs atoms for Seat", unknown=0, failures=[failure] if code else [])
            self.ordinary(model, code, dict(kind=kind), **fields)
            for wrong in (1 - code, bool(code)):
                with self.subTest(model=model, exit=wrong), self.assertRaises(ValueError):
                    self.ordinary(model, wrong, dict(kind=kind), **fields)

    def test_experimental_exit_types(self):
        for case in read_evidence()["cases"]["option.present"]:
            code, answer = case["answer"]
            with redirect_stdout(StringIO()):
                check_last(case)
                for wrong in (bool(code), float(code), str(code)):
                    with self.subTest(status=answer["result"]["status"], exit=wrong), self.assertRaises(ValueError):
                        check_last(dict(case, answer=[wrong, answer]))


if __name__ == "__main__":
    unittest.main()
