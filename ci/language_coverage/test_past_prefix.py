"""Check the ordinary trigger and certified trace independently on pinned receipts."""
from copy import deepcopy
import unittest

from validate import ALL, outcome, snapshot


# Rust stops at the trigger for deadlines. Weak previous fails on the stutter.
TRACES = {
    "within.deadline": ([0], [0, 3, 2]),
    "bounded.leads_to": ([0, 1], [0, 1, 3, 2]),
    "PastFormula.WeakPreviously": ([0, 3, 3], [0, 3, 3]),
}


class PastPrefix(unittest.TestCase):
    def setUp(self):
        self.cases = snapshot()["cases"]

    def test_recorded_pairs(self):
        for key, (rust, lean) in TRACES.items():
            positive, negative = self.cases[key]
            for i, case in enumerate((positive, negative)):
                with self.subTest(key=key, model=ALL[key][i][1]):
                    self.assertEqual(outcome(key, case, *ALL[key][i], i == 1), ("checked", ""))
            with self.subTest(key=key, witness="negative"):
                trace = negative["stock"][1]["trace"]
                result = negative["answer"][1]["result"]
                self.assertEqual([step["state"]["n"] for step in trace], rust)
                self.assertEqual([state["n"] for state in result["past"]["lasso"]["states"]], lean)
                self.assertEqual(result["states"], len(lean))

    def assert_rejected(self, key, case, reason):
        with self.assertRaises(ValueError) as error:
            outcome(key, case, *ALL[key][1], True)
        self.assertEqual(str(error.exception), reason)

    def test_wrong_traces(self):
        for key, (rust, lean) in TRACES.items():
            substitutions = [(lean, rust)]
            if key == "PastFormula.WeakPreviously":
                substitutions = [([0, 3], [0, 3]), ([0, 3, 2], [0, 3, 2])]
            for wrong_rust, wrong_lean in substitutions:
                with self.subTest(key=key, lean=wrong_lean):
                    case = deepcopy(self.cases[key][1])
                    result = case["answer"][1]["result"]
                    result["past"]["lasso"]["states"] = [{"n": n} for n in wrong_lean]
                    # A stale count would fail the envelope before the trace check.
                    result["states"] = len(wrong_lean)
                    self.assert_rejected(key, case, "wrong past trace")

                with self.subTest(key=key, rust=wrong_rust):
                    case = deepcopy(self.cases[key][1])
                    trace = case["stock"][1]["trace"]
                    if key == "PastFormula.WeakPreviously":
                        del trace[len(wrong_rust):]
                        trace[-1]["state"]["n"] = wrong_rust[-1]
                    else:
                        action = "State::detour" if key == "bounded.leads_to" else "State::bypass"
                        for n in wrong_rust[len(trace):]:
                            trace.append(dict(action=action, args=[], state=dict(n=n)))
                    self.assert_rejected(key, case, "wrong Rust trace")

    def test_invented_loops(self):
        for key in TRACES:
            with self.subTest(key=key, loop="Rust"):
                case = deepcopy(self.cases[key][1])
                case["stock"][1]["back_to"] = 0
                self.assert_rejected(key, case, "unexpected Rust loop")
            with self.subTest(key=key, loop="Lean"):
                case = deepcopy(self.cases[key][1])
                case["answer"][1]["result"]["past"]["lasso"]["back"] = 0
                self.assert_rejected(key, case, "wrong past trace")


if __name__ == "__main__":
    unittest.main()
