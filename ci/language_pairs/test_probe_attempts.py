"""Exercise diagnostic attempt histories with saved CLI answers and no proof runner."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest

sys.path.insert(0, "ci/language_coverage")
from last import probe
from middle import receipt_checks
from probe_attempts import check_attempts
from validate import read_evidence


def raw(attempt):
    # run.collect flattens these counts. The last probe reads the raw log.
    return attempt | {key: {"processes": attempt[key]} for key in ("audit", "replay")}


def check_last(case):
    _, _, entry, _, model = case["command"]
    code, stock = case["stock"]
    # Restore the ordinary CLI fields omitted by the collector. live_ok
    # satisfies safety but misses the requested deadlock, hence exit 1.
    stock = dict(stock, spec=entry, model=model, expectation_matched=(code == 0))
    if model == "live_ok":
        row = dict(id="expect.deadlock", negative="deadlock", omitted_ok="expect")
        stock["expected"] = "deadlock"
    else:
        row = dict(id="option.present", negative="invariant:State::present", omitted_ok="-", omitted_bad="-")
    data = dict(entry=entry, model=model, lower=case["lowered"], ordinary=[code, stock, ""],
                experimental=[*case["answer"], ""], attempts=[raw(a) for a in case["attempts"]])
    probe.check(row, data, model == "absent")


def check_middle(case):
    _, _, entry, _, model = case["command"]
    if model == "live_ok":
        receipt_checks.deadlock(case, entry, model, False, 3)
    elif model == "absent":
        receipt_checks.audited(case, model, case["answer"][1]["result"],
                               "SourceStatementV11.Claim", {"spans"}, {"predicateFalse": {"slot": 0}})
    else:
        receipt_checks.audited(case, model, case["answer"][1]["result"],
                               "SourceStatementV11.Claim", {"proposed"})


class ProbeAttempts(unittest.TestCase):
    def history(self, case, label, *attempts, accept=False):
        for check in (check_last, check_middle):
            with self.subTest(history=label, consumer=check.__name__), redirect_stdout(StringIO()):
                record = dict(case, attempts=list(attempts))
                if accept:
                    check(record)
                else:
                    with self.assertRaises(ValueError):
                        check(record)

    def test_full(self):
        good, bad = read_evidence()["cases"]["option.present"]
        success, = good["attempts"]
        other, = bad["attempts"]
        refutation = dict(other, model=success["model"], request=success["request"])
        timeout = dict(success, status="unverified", reason="resource timeout", route="-",
                       statement="-", audit=0, replay=0)

        self.history(good, "success", success, accept=True)
        self.history(bad, "refutation", other, accept=True)
        self.history(good, "success then timeout", success, timeout)
        self.history(good, "success then audit=0", success, dict(success, audit=0))
        self.history(good, "refutation then success", refutation, success)
        self.history(good, "timeout", timeout)
        self.history(good, "timeout then success", timeout, success, accept=True)
        self.history(good, "empty")
        self.history(good, "wrong statement", dict(success, statement="other"))
        for counter in ("audit", "replay"):
            for value in (True, 1.5, 0, -1):
                self.history(good, f"{counter}={value}", success | {counter: value})
        for field in ("request", "model"):
            wrong = {field: other[field]}
            self.history(good, f"wrong {field}", success | wrong)
            self.history(good, f"wrong {field} timeout then success", timeout | wrong, success)
            self.history(good, f"timeout then wrong {field}", timeout, success | wrong)

    def test_zero_request_in_receipt_and_attempts(self):
        for original in read_evidence()["cases"]["option.present"]:
            case = deepcopy(original)
            result = case["answer"][1]["result"]
            result["receipt"]["request"] = "0" * 64
            for attempt in case["attempts"]:
                attempt["request"] = "0" * 64
            with self.subTest(status=result["status"]), redirect_stdout(StringIO()):
                with self.assertRaisesRegex(ValueError, "invalid request digest"):
                    check_last(case)

    def test_matching_request_digest(self):
        good, _ = read_evidence()["cases"]["option.present"]
        result = good["answer"][1]["result"]
        final = raw(good["attempts"][-1])

        def check_request(request):
            receipt = dict(result["receipt"], request=request)
            check_attempts([dict(final, request=request)], final["model"], dict(result, receipt=receipt))

        check_request("0" * 63 + "1")
        for request in ("", "a" * 63, "a" * 65, " " * 64, "a" * 64 + "\n", "g" * 64,
                        "A" * 64, "0" * 64, None, True, 10**63):
            with self.subTest(request=request), self.assertRaisesRegex(ValueError, "invalid request digest"):
                check_request(request)

    def test_projection(self):
        case = json.loads(Path("ci/language_pairs/middle/receipts.json").read_text())["live_ok"]
        proposal, final = case["attempts"]
        timeout = dict(proposal, status="unverified", reason="resource timeout", route="-",
                       statement="-", audit=0, replay=0)
        self.history(case, "projection", proposal, final, accept=True)
        self.history(case, "projection after retry", timeout, proposal, final, accept=True)
        self.history(case, "projection without proposal", final, accept=True)
        shifted = final["reason"].replace("expect@3", "expect@4")
        self.history(case, "both positions shifted", dict(proposal, reason=shifted), dict(final, reason=shifted))
        self.history(case, "lone final position shifted", dict(final, reason=shifted))
        code, answer = case["answer"]
        induction = dict(answer, result=dict(answer["result"], engine="induction"))
        self.history(dict(case, answer=[code, induction]), "non-finite retry", proposal, final)
        self.history(case, "missing proposal reason", dict(proposal, reason="-"), final)
        self.history(case, "different projection reason", dict(proposal, reason=shifted), final)
        unexplained = proposal["reason"].partition(" (")[0]
        self.history(case, "different explanation", dict(proposal, reason=unexplained), final)
        for reason in ("", " \t", "-", " - "):
            self.history(case, f"matching placeholder {reason!r}",
                         dict(proposal, reason=reason), dict(final, reason=reason))
        self.history(case, "wrong proposal route", dict(proposal, route="whole"), final)
        self.history(case, "wrong final route", proposal, dict(final, route="slots"))
        self.history(case, "wrong proposal statement", dict(proposal, statement="other"), final)
        self.history(case, "proposal replay=True", dict(proposal, replay=True), final)
        self.history(case, "projection final audit=0", proposal, dict(final, audit=0))
        self.history(case, "duplicate proposal", proposal, proposal, final)
        self.history(case, "intervening timeout", proposal, timeout, final)
        self.history(case, "projection then timeout", proposal, final, timeout)

    def test_projection_preserves_occurrence_order(self):
        case = json.loads(Path("ci/language_pairs/middle/receipts.json").read_text())["live_ok"]
        final = raw(case["attempts"][-1])
        scope = dict(constraints=[], pending=[], omitted=[["properties", 2], ["properties", 4]])
        result = dict(status=final["status"], receipt=case["answer"][1]["result"]["receipt"],
                      engine="finite", scope=scope)
        for settings in ("properties@2, properties@4",
                         "properties@2 at a.spock bytes 10..20, properties@4 at b.spock bytes 30..40 (open)"):
            check_attempts([dict(final, reason="projected: " + settings)], "live_ok", result)
        for reason in ("projected: properties@4, properties@2", "projected: properties@2",
                       "projected: properties@2, properties@2", None):
            with self.subTest(reason=reason), self.assertRaises(ValueError):
                check_attempts([dict(final, reason=reason)], "live_ok", result)
        for invalid in (None, {}, {"omitted": [["properties"]]}, {"omitted": [["properties", True]]}):
            with self.subTest(scope=invalid), self.assertRaises(ValueError):
                check_attempts([final], "live_ok", dict(result, scope=invalid))

    def test_matching_invalid_models(self):
        case = json.loads(Path("ci/language_pairs/middle/receipts.json").read_text())["live_ok"]
        result = case["answer"][1]["result"]
        for model in ("", " \t", None, 1):
            with self.subTest(model=model):
                attempts = [dict(raw(a), model=model) for a in case["attempts"]]
                with self.assertRaises(ValueError):
                    check_attempts(attempts, model, result)

    def test_optimized_import_stops_before_running_probe(self):
        cmd = [sys.executable, "-B", "ci/language_pairs/last/probe.py", "unknown-id"]
        env = dict(os.environ, PYTHONPATH="ci/language_coverage", PYTHONOPTIMIZE="2")
        proc = subprocess.run(cmd, env=env, capture_output=True, text=True)
        self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                         (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    unittest.main()
