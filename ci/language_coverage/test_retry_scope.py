"""Offline controls for the archived retry pair and its test-only expectation."""
from copy import deepcopy
import json
import subprocess
import sys
import unittest


def evaluate_retry():
    from validate import ALL, evaluate, outcome, read_evidence

    data = read_evidence()
    coin, refusal = data["cases"]["chance.retry"]
    answer, proposal_reason = json.load(sys.stdin)
    if answer is not None:
        refusal["answer"] = answer
    if proposal_reason is not None:
        refusal["attempts"][0]["reason"] = proposal_reason
    try:
        row = evaluate(data)["chance.retry"]
    except ValueError as error:
        return {"error": str(error)}
    positive, negative = ALL["chance.retry"]
    return {"coin": coin, "refusal": refusal, "row": row,
            "positive": outcome("chance.retry", coin, *positive, False),
            "negative": outcome("chance.retry", refusal, *negative, True)}


def check_retry(answer=None, proposal_reason=None):
    # corpus.py requires assertions. Keep the mutations and unittest checks in
    # the calling interpreter even under -OO, and isolate only the validator.
    run = subprocess.run([sys.executable, "-E", "-B", __file__, "--evaluate"],
                         input=json.dumps([answer, proposal_reason]), text=True, stdout=subprocess.PIPE, check=True)
    return json.loads(run.stdout)


class RetryScope(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.archive = check_retry()
        if "error" in cls.archive:
            raise ValueError(cls.archive["error"])

    def setUp(self):
        self.refusal = deepcopy(self.archive["refusal"])
        self.answer = self.refusal["answer"]
        self.result = self.answer[1]["result"]

    def test_only_the_refutation_omits_the_expectation(self):
        code, coin = self.archive["coin"]["answer"]
        self.assertEqual((coin["model"], code, coin["result"]["status"]), ("fair_coin", 0, "verified-full"))
        self.assertEqual(self.answer[1]["model"], "scheduler_can_refuse")
        code, ordinary = self.refusal["stock"]
        self.assertEqual(code, 0)
        self.assertEqual(ordinary["outcome"], {"kind": "property", "name": "State::delivery_guaranteed"})
        self.assertEqual((self.answer[0], self.result["status"]), (1, "refuted"))
        self.assertEqual(self.result["failure"], {"propertyFalse": {"position": 3, "index": 0}})
        self.assertEqual(self.result["scope"]["omitted"], [["expect", 4]])
        self.assertEqual(self.archive["positive"], ["checked", ""])
        category, reason = self.archive["negative"]
        self.assertEqual(category, "partial")
        self.assertIn("expect@4 remains outside the negative claim", reason)
        self.assertEqual(self.archive["row"], [category, reason + "."])

    def test_missing_expect_omission(self):
        self.result["scope"]["omitted"].clear()
        self.assertEqual(check_retry(self.answer), {"error": "multiple verdicts"})
        self.assertEqual(check_retry(self.answer, "projected: properties@3"), {"error": "omitted target"})

    def test_expect_shifted_to_property_position(self):
        self.result["scope"]["omitted"][0][1] = 3
        self.assertEqual(check_retry(self.answer), {"error": "multiple verdicts"})
        self.assertEqual(check_retry(self.answer, "projected: properties@3, expect@3"), {"error": "omitted target"})

    def test_ordinary_success_cannot_replace_raw_exit(self):
        self.answer[0] = self.refusal["stock"][0]
        self.assertEqual(check_retry(self.answer), {"error": "wrong exit"})


if __name__ == "__main__":
    if sys.argv[1:] == ["--evaluate"]:
        print(json.dumps(evaluate_retry()))
    else:
        unittest.main(verbosity=2)
