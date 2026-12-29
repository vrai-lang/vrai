"""Offline receipt controls for direct sequence methods and generated callbacks."""
from copy import deepcopy
from hashlib import sha256
import json
import subprocess
import sys
import unittest

from cases import HERE
from expansion import CANDIDATES, additions
from run import digest


DIRECT = ("method.seq.all", "method.seq.any", "method.seq.map")
PAIRS = additions()
PILOT = json.loads((HERE / "evidence.json").read_text())["cases"]["option.present"]


def example(key: str, broken: bool) -> dict:
    # Rebind the archived toggle/jump invariant to the live fixture and model.
    entry, model = PAIRS[key][broken]
    case = deepcopy(PILOT[broken])
    case["command"][2] = entry
    case["command"][4] = model
    case["files"] = {entry: digest(entry)}
    if broken:
        case["stock"][1]["outcome"]["name"] = CANDIDATES[key].duty
    record = case["answer"][1]
    attempt, = case["attempts"]
    record["model"] = attempt["model"] = model
    record["result"]["receipt"]["request"] = attempt["request"] = sha256(model.encode()).hexdigest()
    return case


def compose(case: dict, broken: bool, generated: list[str]) -> None:
    result = case["answer"][1]["result"]
    result.update(engine="finite", generics=dict(copies=[], idle=[], generated=generated))
    result["receipt"].pop("invariants", None)
    attempt, = case["attempts"]
    result["receipt"]["statement"] = attempt["statement"] = "ComposeStatementV11.Claim"
    attempt["route"] = "spansC" if broken else "whole"


def verdict(key: str, broken: bool, case: dict) -> str:
    # corpus.py requires assertions. Keep mutations and unittest checks in
    # the optimized interpreter and run only validation in a normal child.
    if sys.flags.optimize:
        proc = subprocess.run([sys.executable, "-E", "-B", __file__, "--validate"],
                              input=json.dumps([key, broken, case]), text=True, stdout=subprocess.PIPE, check=True)
        return json.loads(proc.stdout)

    from validate import outcome

    try:
        return outcome(key, case, *PAIRS[key][broken], broken)[0]
    except (AssertionError, ValueError) as error:
        return str(error)


class SequenceReceipts(unittest.TestCase):
    def test_direct_invariants(self):
        for key in DIRECT:
            for broken in (False, True):
                with self.subTest(key=key, broken=broken):
                    case = example(key, broken)
                    result = case["answer"][1]["result"]
                    self.assertEqual(result["receipt"]["statement"], "SourceStatementV11.Claim")
                    self.assertEqual(case["attempts"][-1]["route"], "spans" if broken else "proposed")
                    self.assertEqual(verdict(key, broken, case), "checked")

    def test_direct_invariants_reject_callback_evidence(self):
        for key in DIRECT:
            for broken in (False, True):
                with self.subTest(key=key, broken=broken):
                    case = example(key, broken)
                    names = ["Fn?0", "apply?0"]
                    case["answer"][1]["result"]["generics"] = dict(copies=[], idle=[], generated=names)
                    self.assertIn("a part that it cannot have", verdict(key, broken, case))
                    # Even a self-consistent receipt for the old callback is wrong.
                    compose(case, broken, names)
                    self.assertIn("another statement", verdict(key, broken, case))

    def test_direct_invariants_require_matching_audit(self):
        for key in DIRECT:
            for broken in (False, True):
                for field, value, error in (("statement", "StepStatementV11.Claim", "audit mismatch"),
                                            ("request", "a" * 64, "attempt for another request"),
                                            ("audit", True, "audit mismatch")):
                    with self.subTest(key=key, broken=broken, field=field):
                        case = example(key, broken)
                        case["attempts"][-1][field] = value
                        self.assertEqual(verdict(key, broken, case), error)

    def test_generated_callbacks_require_exact_composition(self):
        for key in ("method.seq.fold", "local-function"):
            for broken in (False, True):
                with self.subTest(key=key, broken=broken):
                    case = example(key, broken)
                    self.assertEqual(verdict(key, broken, case), "wrong composition")
                    names = ["Fn?0", "apply?0"]
                    compose(case, broken, names)
                    if key == "method.seq.fold":
                        self.assertEqual(verdict(key, broken, case), "wrong composition")
                        names.append("fold?0")
                    self.assertEqual(verdict(key, broken, case), "checked")


if __name__ == "__main__":
    if sys.argv[1:] == ["--validate"]:
        print(json.dumps(verdict(*json.load(sys.stdin))))
    else:
        unittest.main(verbosity=2)
