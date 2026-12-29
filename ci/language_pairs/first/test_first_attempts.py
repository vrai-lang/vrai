"""Exercise the first probe with raw JSONL attempts at the CLI boundary."""
from contextlib import redirect_stdout
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path[:0] = ["ci/language_coverage", "ci/language_pairs"]
from first import probe
from probe_attempts import check_attempts


RECEIPT = dict(request="a" * 64, statement="SourceStatementV11.Claim")
SUCCESS = dict(model="inclusive_ok", status="verified-full", **RECEIPT,
               audit=dict(processes=1), replay=dict(processes=1))
TIMEOUT = dict(SUCCESS, status="unverified", statement="-", reason="resource timeout",
               audit=dict(processes=0), replay=dict(processes=0))


def check(*attempts, stem="inclusive", broken=False, **overrides):
    model = stem + ("_bad" if broken else "_ok")
    stock = dict(outcome=dict(kind="ok"), unchecked=[], trace=[])
    result = dict(status="verified-full", receipt=RECEIPT, engine="finite")
    if broken:
        stock.update(outcome=dict(kind="invariant", name="State::safe"), trace=[dict(state={})])
        result.update(status="refuted", failure=dict(predicateFalse=dict(slot=0)),
                      scope=dict(constraints=[], omitted=[], pending=[]))
    result.update(overrides)

    def run(command, **kwargs):
        code = int(broken)
        if "--experimental-source-certificate" in command:
            log.write_text("".join(json.dumps(a) + "\n" for a in attempts))
            output = dict(model=model, result=result)
            if result["status"] == "unverified":
                code = 15
        else:
            output = stock
        return subprocess.CompletedProcess(command, code, json.dumps(output), "")

    with tempfile.TemporaryDirectory() as tmp, redirect_stdout(StringIO()):
        log = Path(tmp) / "attempts.jsonl"
        with patch.object(subprocess, "run", run):
            return probe.check(probe.ROOT / f"{stem}.spock", model, broken, log)


class FirstAttempts(unittest.TestCase):
    def test_reader_pairs_require_full_and_slot_zero_refutation(self):
        for stem in ("handler", "function_const"):
            with self.subTest(stem=stem):
                good = dict(SUCCESS, model=stem + "_ok")
                bad = dict(SUCCESS, model=stem + "_bad", status="refuted")
                self.assertEqual(check(good, stem=stem)["status"], "verified-full")
                self.assertEqual(check(bad, stem=stem, broken=True)["failure"],
                                 {"predicateFalse": {"slot": 0}})
                with self.assertRaises(ValueError):
                    check(bad, stem=stem, broken=True, failure=dict(predicateFalse=dict(slot=1)))
                with self.assertRaises(ValueError):
                    check(bad, dict(bad, replay=dict(processes=0)), stem=stem, broken=True)

    def test_obsolete_reader_errors_no_longer_pass(self):
        for stem, reason in (("handler", "a step changes self, and init does not"),
                             ("function_const", "gap: type at 35")):
            with self.subTest(stem=stem), self.assertRaises(ValueError):
                check(stem=stem, status="unverified", reason=reason)

    def test_retry_order(self):
        self.assertEqual(check(TIMEOUT, SUCCESS)["status"], "verified-full")
        with self.assertRaises(ValueError):
            check(SUCCESS, TIMEOUT)

    def test_invalid_histories(self):
        for history in ((), (SUCCESS, dict(SUCCESS, audit=dict(processes=0))),
                        (dict(SUCCESS, status="refuted"), SUCCESS),
                        (dict(TIMEOUT, model="inclusive_bad"), SUCCESS),
                        (dict(TIMEOUT, request="b" * 64), SUCCESS),
                        (dict(SUCCESS, statement="other"),)):
            with self.subTest(history=history), self.assertRaises(ValueError):
                check(*history)

    def test_boolean_process_counts(self):
        for counter in ("audit", "replay"):
            for value in (True, False):
                with self.subTest(counter=counter, value=value), self.assertRaises(ValueError):
                    check(SUCCESS | {counter: dict(processes=value)})

    def test_projection_history_does_not_relax_full_verdict(self):
        # The shared audit rule permits this retry. First still requires Full.
        result = dict(status="verified-projected", receipt=RECEIPT, engine="finite")
        proposal = dict(SUCCESS, status=result["status"], route="proposed", reason="omitted expect")
        final = dict(proposal, route="whole")
        check_attempts([proposal, final], "inclusive_ok", result)
        with self.assertRaises(ValueError):
            check_attempts([proposal, dict(final, reason="other")], "inclusive_ok", result)
        with self.assertRaises(ValueError):
            check(proposal, final, **result)

    def test_optimized_probe_stops_before_collection(self):
        env = dict(os.environ, PYTHONPATH="ci/language_coverage")
        for flags, settings in [(["-OO"], env), ([], dict(env, PYTHONOPTIMIZE="2"))]:
            with self.subTest(flags=flags):
                proc = subprocess.run([sys.executable, "-B", *flags, probe.__file__, "unknown-id"],
                                      env=settings, capture_output=True, text=True)
                self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                 (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    unittest.main(verbosity=2)
