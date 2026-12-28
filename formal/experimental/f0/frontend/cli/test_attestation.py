"""Exercise receipt checks in an isolated checkout, without building the library."""
import json
from pathlib import Path
import runpy
import shutil
import tempfile
import unittest

import check


class Attestation(unittest.TestCase):
    def setUp(self) -> None:
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        root = Path(temp.name)
        here = check.HERE
        self.frontend = root / here.parent.relative_to(here.parents[4])
        self.statements = self.frontend / "statement_v11"
        self.statements.mkdir(parents=True)
        (self.frontend / "cli").mkdir()
        shutil.copy(here.parents[1] / "cache_build.py", self.frontend.parent)
        shutil.copy(here.parent / "worker_limit.py", self.frontend)
        script = shutil.copy(here / "check.py", self.frontend / "cli")
        for manifest in ("p1.json", "p1_omission.json", "p1_inductive.json", "p1_hidden.json", "p1_grade.json",
                         "p1_progress.json", "p1_recurrence.json", "p1_continuation.json"):
            shutil.copy(here.parent / "statement_v11" / manifest, self.statements)
        for source in check.SOURCES.values():
            target = root / source.resolve().relative_to(here.parents[4])
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy(source, target)
        checker = runpy.run_path(script)
        self.attested = checker["attested"]
        self.pinned = checker["pinned"]
        self.refusal = checker["Refusal"]
        self.receipt = dict(request="1" * 64, statement="SourceStatementV11.Claim")
        self.inputs = {"request": b"1" * 64}
        self.attested(self.receipt, self.inputs, ["expect"])

    def test_wrapper_and_non_dispatched_statement_cannot_be_receipts(self) -> None:
        for claim in ("OmissionStatementV11.Claim", "InductiveStatementV11.Claim", "HiddenStatementV11.Claim",
                      "ContinuationStatementV11.Claim", "GradeStatementV11.Claim",
                      "LanguageStatementV11.Claim", "SourceStatementV11.ImportClaim"):
            with self.subTest(claim=claim), self.assertRaisesRegex(self.refusal, "without a review entry"):
                self.attested(dict(self.receipt, statement=claim), self.inputs)

    def test_grade_pins_are_independent_of_the_raw_receipt(self) -> None:
        self.pinned(*check.GRADE)
        with (self.statements / "GradeStatementV11.lean").open("ab") as source:
            source.write(b"\n-- stale grade\n")
        self.attested(self.receipt, self.inputs, ["expect"])
        with self.assertRaises(self.refusal):
            self.pinned(*check.GRADE)

    def test_each_state_wrapper_requires_its_own_pins(self) -> None:
        for field, module in (("inductive", "InductiveStatementV11"), ("hidden", "HiddenStatementV11"),
                              ("continuation", "ContinuationStatementV11")):
            with self.subTest(field=field):
                inputs = self.inputs | {"original.json": b"{}", "graph.json": b"{}"}
                wrapper = {field: dict(position=2, names=["check"])}
                self.attested(self.receipt, inputs, **wrapper)
                with (self.statements / f"{module}.lean").open("ab") as source:
                    source.write(b"\n-- changed since pinning\n")
                self.attested(self.receipt, inputs)
                with self.assertRaises(self.refusal):
                    self.attested(self.receipt, inputs, **wrapper)

    def test_edited_import_with_original_pins(self) -> None:
        receipts = [self.receipt, dict(self.receipt, statement="ProgressStatementV11.Claim"),
                    dict(self.receipt, statement="RecurrenceStatementV11.Claim")]
        for receipt in receipts:
            self.attested(receipt, self.inputs)
        with (self.frontend / "v11/V11System.lean").open("ab") as source:
            source.write(b"\n-- changed since pinning\n")
        for receipt in receipts:
            with self.subTest(claim=receipt["statement"]), self.assertRaises(self.refusal):
                self.attested(receipt, self.inputs)

    def test_edited_wrapper_only_withholds_omissions(self) -> None:
        with (self.statements / "OmissionStatementV11.lean").open("ab") as source:
            source.write(b"\n-- changed since pinning\n")
        self.attested(self.receipt, self.inputs)
        with self.assertRaises(self.refusal):
            self.attested(self.receipt, self.inputs, ["expect"])

    def test_missing_and_incomplete_pins_including_matching_holes(self) -> None:
        for file, omissions in (("p1.json", []), ("p1_omission.json", ["expect"])):
            path = self.statements / file
            original = path.read_bytes()
            path.unlink()
            with self.assertRaises(self.refusal):
                self.attested(self.receipt, self.inputs, omissions)
            listed = json.loads(original)
            key = next(k for k in listed["inputs"] if k.endswith("/V11System.lean"))
            del listed["inputs"][key]
            for missing in ("input", "input and module"):
                if missing == "input and module":
                    del listed["modules"]["V11System"]
                with self.subTest(file=file, missing=missing):
                    path.write_text(json.dumps(listed))
                    with self.assertRaises(self.refusal):
                        self.attested(self.receipt, self.inputs, omissions)
            path.write_bytes(original)
