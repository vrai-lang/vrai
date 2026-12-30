"""Mutate the installed commands' replies, keeping both calls of each control."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from copy import deepcopy
import os
from pathlib import Path
import subprocess
import unittest

from ci.language_pairs.stateful_assumptions import check


class AssertionGuard(unittest.TestCase):
    def test_optimized_scripts_refuse_before_collection(self):
        for script in ("check.py", "test_check.py"):
            for flags, level in ((["-OO"], "0"), ([], "2")):
                with self.subTest(script=script, flags=flags, level=level):
                    proc = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name(script)],
                                          env=dict(os.environ, PYTHONOPTIMIZE=level), capture_output=True)
                    self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                     (1, b"", b"corpus checks require assertions\n"))
                    print(script, flags or "PYTHONOPTIMIZE=2", "exit", proc.returncode,
                          "stdout", repr(proc.stdout), "stderr", repr(proc.stderr), flush=True)


class StatefulAssumptions(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.samples = check.collect()

    def calls(self, label: str) -> dict:
        return deepcopy(self.samples[label][1])

    def reject(self, label: str, calls: dict, reason: str) -> None:
        with self.assertRaisesRegex(ValueError, "^" + reason):
            check.validate(self.samples[label][0], calls)

    def test_installed_commands_and_distinct_requests(self):
        requests = set()
        for label, (target, calls) in self.samples.items():
            with self.subTest(label=label):
                check.validate(target, calls)
                self.assertNotIn(target.request, requests)
                requests.add(target.request)
                print(label, "request", target.request, "ordinary", calls["ordinary"]["exit"],
                      "f0", calls["f0"]["exit"], calls["f0"]["report"]["result"]["status"], flush=True)
        self.assertEqual(len(requests), 9)

    def test_same_failed_name_cannot_identify_the_model(self):
        for mode, reason in (("ordinary", "wrong ordinary target"), ("f0", "wrong f0 envelope")):
            with self.subTest(mode=mode):
                changed = self.calls("admitted_bad")
                changed[mode]["report"]["model"] = "alone_bad"
                self.reject("admitted_bad", changed, reason)
        changed = self.calls("admitted_bad")
        changed["f0"]["attempts"][-1]["model"] = "alone_bad"
        self.reject("admitted_bad", changed, "wrong f0 request")

    def test_import_only_change_invalidates_both_calls_and_the_old_request(self):
        old, new = self.calls("repeated"), self.calls("changed_import")
        for mode in ("ordinary", "f0"):
            with self.subTest(mode=mode):
                before, after = old[mode]["files"], new[mode]["files"]
                self.assertEqual(before["assumptions.spock"], after["assumptions.spock"])
                self.assertNotEqual(before["threshold.spock"], after["threshold.spock"])
                self.assertEqual(old[mode]["command"], new[mode]["command"])
                self.reject("changed_import", {**new, mode: old[mode]}, "stale graph")
        # A fresh file manifest cannot rescue the old attempt log.
        new["f0"]["attempts"] = old["f0"]["attempts"]
        self.reject("changed_import", new, "wrong f0 request")

    def test_repeated_name_does_not_select_an_occurrence(self):
        stale = self.calls("repeated")["f0"]
        shifted = self.calls("shifted")
        shifted["f0"]["source_assumptions"] = stale["source_assumptions"]
        self.reject("shifted", shifted, "wrong source occurrence")
        for index in (2, True, 1.0):
            with self.subTest(index=index):
                changed = self.calls("repeated")
                changed["ordinary"]["source_assumptions"][1]["index"] = index
                self.reject("repeated", changed, "wrong source occurrence")
        changed = self.calls("repeated")
        changed["ordinary"]["report"]["outcome"]["index"] = 1
        self.reject("repeated", changed, "wrong ordinary outcome")
        changed = self.calls("repeated")
        for row in (changed["f0"]["report"]["result"], changed["f0"]["attempts"][-1]):
            row["reason"] = row["reason"].replace("assumption 1", "assumption 2")
        self.reject("repeated", changed, "wrong reader stop")

    def test_stateless_claim_cannot_answer_the_stateful_request(self):
        changed = self.calls("admitted_bad")
        raw = self.calls("alone_bad")["f0"]
        changed["f0"]["report"]["result"] = raw["report"]["result"]
        self.reject("admitted_bad", changed, "unexpected evidence on exit 15")
        changed["f0"]["exit"] = raw["exit"]
        self.reject("admitted_bad", changed, "wrong unverified exit")
        changed = self.calls("admitted_bad")
        receipt = raw["report"]["result"]["receipt"]
        changed["f0"]["report"]["result"]["receipt"] = dict(receipt, request=self.samples["admitted_bad"][0].request)
        self.reject("admitted_bad", changed, "unexpected evidence on exit 15")

    def test_shifted_stateless_occurrence_or_false_slot_is_rejected(self):
        for key, value in (("position", 2), ("index", 1), ("index", False), ("name", "fault")):
            with self.subTest(key=key, value=value):
                changed = self.calls("alone_bad")
                changed["f0"]["report"]["result"]["assumptions"][0][key] = value
                self.reject("alone_bad", changed, "wrong checked claim")
        changed = self.calls("alone_bad")
        changed["f0"]["report"]["result"]["failure"] = {"false": False}
        self.reject("alone_bad", changed, "wrong checked claim")

    def test_exit_15_never_supplies_a_checked_failure(self):
        for label in ("admitted_bad", "false_first", "fault_first", "repeated", "init_fault", "changed_import", "shifted"):
            for extra in (dict(failure={"false": 0}), dict(failure={"undefined": 0}),
                          dict(status="assumptions-refuted"), dict(checked=True)):
                with self.subTest(label=label, extra=extra):
                    changed = self.calls(label)
                    changed["f0"]["report"]["result"].update(extra)
                    self.reject(label, changed, "unexpected evidence on exit 15")
        changed = self.calls("false_first")
        changed["f0"]["attempts"][-1]["failure"] = {"false": 0}
        self.reject("false_first", changed, "checked attempt on refusal")
        changed = self.calls("repeated")
        changed["f0"]["report"]["test_grade"] = {"matched": True}
        self.reject("repeated", changed, "wrong f0 envelope")

    def test_verdict_needs_the_audit_and_request_from_this_call(self):
        for label in ("admitted_ok", "alone_bad"):
            with self.subTest(label=label):
                changed = self.calls(label)
                changed["f0"]["attempts"][-1]["audit"]["processes"] = 0
                self.reject(label, changed, "invalid audit process count")
                changed = self.calls(label)
                changed["f0"]["report"]["result"]["receipt"]["request"] = self.samples["admitted_bad"][0].request
                self.reject(label, changed, "wrong checked claim")
        changed = self.calls("admitted_ok")
        changed["f0"]["report"]["result"]["receipt"]["invariants"] = "declared"
        self.reject("admitted_ok", changed, "wrong checked claim")

    def test_false_fault_and_initializer_are_distinguishable(self):
        changed = self.calls("false_first")
        changed["ordinary"]["report"]["outcome"] = self.calls("fault_first")["ordinary"]["report"]["outcome"]
        self.reject("false_first", changed, "wrong ordinary outcome")
        changed = self.calls("fault_first")
        changed["ordinary"]["report"]["outcome"] = self.calls("init_fault")["ordinary"]["report"]["outcome"]
        self.reject("fault_first", changed, "wrong evaluation error")
        changed = self.calls("admitted_bad")
        changed["ordinary"]["report"]["generated"] = 1
        self.reject("admitted_bad", changed, "reached a state")


if __name__ == "__main__":
    unittest.main()
