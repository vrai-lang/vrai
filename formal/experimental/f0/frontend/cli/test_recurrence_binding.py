"""Exercise prove-recurrence with controlled CLI replies and exit codes."""
import io
import json
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from pathlib import Path

import prove_cases


PREMISES = {"finished": "witnessed", "separate": "impossible", "implicit_idle": "unknown", "siblings": "unknown"}
REFUSALS = ("common", "stutter", "raw", "blocked", "trapped", "bad_goal", "malformed_guard")
REQUEST = "ab" * 32


def reply(model: str) -> dict:
    full = model in PREMISES and model != "siblings"
    receipt = dict(request=REQUEST, statement="SourceStatementV11.Claim")
    result = dict(status="verified-full-constrained" if full else "verified-projected", receipt=receipt)
    row = dict(model=model, backend="kernel", method="finite", varying=[], corpus_credit=False,
               status="proved" if full else "incomplete", scope="fixed", proved_scope="fixed" if full else None,
               request=REQUEST, requested=["safety", "properties"], checked=["safety", "properties"] if full else ["safety"],
               omissions=[] if full else ["fairness@3", "properties@4"], result=result)
    if model in PREMISES:
        receipt["statement"] = "RecurrenceStatementV11.Claim"
        proof = dict(position=4, index=0, condition="each-guard-eventually-always", premise=PREMISES[model])
        for owner in (row, result, receipt):
            owner["conditional_recurrence"] = proof.copy()
        properties = [dict(position=4, index=0, open=False, standing=dict(selected=["live"]))]
        if model == "siblings":
            properties.append(dict(position=4, index=1, open=True, standing=dict(unsupported="outside this implication")))
        result["confined"] = dict(request=REQUEST, properties=properties)
    return row


class RecurrenceBinding(unittest.TestCase):
    def check_replies(self, changed: dict) -> None:
        rows = {model: json.dumps(reply(model)) for model in (*PREMISES, *REFUSALS)}
        rows[changed["model"]] = json.dumps(changed)
        with tempfile.TemporaryDirectory() as tmp, redirect_stdout(io.StringIO()) as output:
            binary = Path(tmp, "spock")
            binary.write_text(f"""#!{sys.executable}
import sys
model = sys.argv[sys.argv.index("--model") + 1]
if "--json" not in sys.argv:
    print("constrained implication for each binding, impossible")
else:
    print({rows!r}[model])
    raise SystemExit(0 if model in ("finished", "separate", "implicit_idle") else 15)
""")
            binary.chmod(0o755)
            prove_cases.main(binary, "recurrence")
            self.assertCountEqual([line.split()[1] for line in output.getvalue().splitlines()], rows)

    def test_full_implications_open_sibling_and_projected_refusals(self) -> None:
        self.check_replies(reply("finished"))

    def test_each_proof_copy_requires_integer_coordinates(self) -> None:
        for copy in ("row", "result", "receipt"):
            for field, value in (("index", False), ("index", 0.0), ("position", 4.0)):
                row = reply("finished")
                result = row["result"]
                owner = {"row": row, "result": result, "receipt": result["receipt"]}[copy]
                owner["conditional_recurrence"][field] = value
                with self.subTest(copy=copy, field=field, value=value), self.assertRaisesRegex(SystemExit, "check failed"):
                    self.check_replies(row)

    def test_confined_properties_require_typed_flags_and_coordinates(self) -> None:
        for slot, field, value in ((0, "open", 0), (1, "open", 1), (0, "index", False),
                                   (0, "position", 4.0), (1, "index", True)):
            row = reply("siblings")
            row["result"]["confined"]["properties"][slot][field] = value
            with self.subTest(slot=slot, field=field, value=value), self.assertRaisesRegex(SystemExit, "check failed"):
                self.check_replies(row)

    def test_matching_requests_must_be_sha256_hex(self) -> None:
        for model, request in (("finished", "z" * 64), ("siblings", "a" * 63), ("finished", [0] * 64)):
            row = reply(model)
            result = row["result"]
            row["request"] = result["receipt"]["request"] = result["confined"]["request"] = request
            with self.subTest(model=model, request=request), self.assertRaisesRegex(SystemExit, "check failed"):
                self.check_replies(row)

    def test_matching_extra_proof_fields_are_rejected(self) -> None:
        row = reply("finished")
        for owner in (row, row["result"], row["result"]["receipt"]):
            owner["conditional_recurrence"]["extra"] = True
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)

    def test_projected_receipt_must_be_an_object(self) -> None:
        row = reply("common")
        row["result"]["receipt"] = []
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)

    def test_siblings_cannot_claim_full_verification(self) -> None:
        row = reply("siblings")
        row["result"]["status"] = "verified-full-constrained"
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)

    def test_mismatched_evidence_and_projected_proofs_are_rejected(self) -> None:
        row = reply("separate")
        row["result"]["receipt"]["request"] = "c" * 64
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)
        row = reply("implicit_idle")
        for owner in (row, row["result"], row["result"]["receipt"]):
            owner["conditional_recurrence"]["premise"] = "witnessed"
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)
        row = reply("common")
        row["result"]["receipt"]["conditional_recurrence"] = reply("finished")["conditional_recurrence"]
        with self.assertRaisesRegex(SystemExit, "check failed"):
            self.check_replies(row)
