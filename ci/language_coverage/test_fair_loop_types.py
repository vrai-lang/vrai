"""The fair.moves refutation needs integer loop indices and initial states."""
from copy import deepcopy
import unittest

import test_matrix
import validate


class FairLoopTypes(unittest.TestCase):
    def test_missing(self):
        entry, model = validate.ALL["fair.moves"][1]
        self.assertEqual(model, "missing")

        def check(case):
            return validate.outcome("fair.moves", case, entry, "missing", True)

        self.assertEqual(check(deepcopy(test_matrix.FAIR_MOVES_REFUTED)), ("checked", ""))

        fields = [
            ("stock.back_to", lambda stock, lasso: stock, "back_to", "wrong Rust loop"),
            ("lasso.back", lambda stock, lasso: lasso, "back", "wrong counterexample loop"),
            ("stock.trace[0].state.n", lambda stock, lasso: stock["trace"][0]["state"],
             "n", "wrong Rust trace"),
            ("lasso.states[0].n", lambda stock, lasso: lasso["states"][0],
             "n", "wrong counterexample loop"),
        ]
        for field, select, key, reason in fields:
            for value in (None, False, 0.0):
                with self.subTest(field=field, value=value):
                    case = deepcopy(test_matrix.FAIR_MOVES_REFUTED)
                    result = case["answer"][1]["result"]
                    target = select(case["stock"][1], result["behavior"]["lasso"])
                    self.assertIs(type(target[key]), int)
                    self.assertEqual(target[key], 0)
                    target[key] = value
                    # Corpus shape checks reject non-integer certificate indices first.
                    shape_error = key == "back" and value is not None
                    error = AssertionError if shape_error else ValueError
                    with self.assertRaises(error) as caught:
                        check(case)
                    exc = caught.exception
                    if shape_error:
                        self.assertEqual(exc.args, (("no loop", result),))
                    else:
                        self.assertEqual(str(exc), reason)


if __name__ == "__main__":
    unittest.main()
