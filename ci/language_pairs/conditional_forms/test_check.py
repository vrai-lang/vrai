"""Check the generated sources and mutate real CLI responses from a single collection."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from contextlib import contextmanager
from copy import deepcopy
import os
from pathlib import Path
import subprocess
from typing import Iterator
import unittest

from ci.language_pairs.conditional_forms import check
from ci.language_pairs.conditional_forms.check import Case

TOGGLE, JUMP = check.MODELS


class Forms(unittest.TestCase):
    def test_only_the_selected_action_changes_after_repairing_safe(self) -> None:
        original = check.FIXTURE.read_bytes()
        total = original.replace(b"{ true }", b"{ true } else { false }")
        for model, action in ((TOGGLE, b"toggle"), (JUMP, b"jump")):
            self.assertEqual(Case("value", model).source()[0], original)
            invalid, start, end = Case("action", model).source()
            prefix = b"action " + action + b"(self) -> State { "
            self.assertEqual(start, total.index(prefix) + len(prefix))
            body = total[start:total.index(b" }\n", start)]
            self.assertEqual(invalid[start:end], b"if self.n >= 0 { " + body + b" }")
            self.assertEqual(invalid[:start] + body + invalid[end:], total)
            explicit = Case("else", model).source()[0]
            self.assertEqual(explicit, invalid[:end] + b" else { self }" + invalid[end:])
            enabled = Case("require", model).source()[0]
            self.assertEqual(enabled, total[:start] + b"require self.n >= 0; " + total[start:])
            self.assertEqual(Case("disabled", model).source()[0], enabled.replace(b">= 0;", b"> 0;"))
        self.assertEqual(check.FIXTURE.read_bytes(), original)

    def test_optimized_scripts_refuse_before_collecting(self) -> None:
        for name in ("check.py", "test_check.py"):
            for flags, level in ((["-O"], "0"), (["-OO"], "0"), ([], "2")):
                with self.subTest(name=name, flags=flags, level=level):
                    result = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name(name)],
                                            env=dict(os.environ, PYTHONOPTIMIZE=level), capture_output=True)
                    self.assertEqual((result.returncode, result.stdout, result.stderr),
                                     (1, b"", b"corpus checks require assertions\n"))
                    print(name, flags or "PYTHONOPTIMIZE=2", "refused", result.returncode, flush=True)


class Installed(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.samples = check.collect()
        cls.rejected = 0

    @classmethod
    def tearDownClass(cls) -> None:
        print("rejected mutations", cls.rejected, flush=True)

    @contextmanager
    def edit(self, case: Case, reason: str) -> Iterator[dict]:
        request, calls = self.samples[case]
        changed = deepcopy(calls)
        with self.subTest(case=case, reason=reason):
            yield changed
            with self.assertRaisesRegex(ValueError, reason):
                check.validate(case, request, changed)
            type(self).rejected += 1

    def test_both_models_and_six_distinct_checked_requests(self) -> None:
        self.assertEqual(set(self.samples), {Case(form, model) for model in (TOGGLE, JUMP)
                                            for form in ("value", "action", "else", "require", "disabled")})
        checked = {request for request, _ in self.samples.values() if request is not None}
        self.assertEqual(len(checked), 6)

    def test_swapped_diagnostics_and_wrong_byte_locations(self) -> None:
        for form, swapped in (("value", check.ACTION), ("action", check.VALUE)):
            for model in (TOGGLE, JUMP):
                case = Case(form, model)
                with self.edit(case, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["report"]["outcome"]["message"] = swapped
                with self.edit(case, "wrong lowering diagnostic") as calls:
                    calls["ordinary"]["diagnostic"]["message"] = swapped
                with self.edit(case, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["report"]["outcome"]["location"]["column"] += 1
                with self.edit(case, "wrong experimental refusal") as calls:
                    calls["experimental"]["report"]["result"]["reason"] = "engine refused: " + swapped

    def test_refusal_carries_no_checked_result_or_attempt(self) -> None:
        proof = self.samples[Case("else", TOGGLE)][1]["experimental"]
        for form in ("value", "action"):
            for model in (TOGGLE, JUMP):
                case = Case(form, model)
                with self.edit(case, "wrong experimental refusal") as calls:
                    calls["experimental"]["report"]["result"]["receipt"] = proof["report"]["result"]["receipt"]
                with self.edit(case, "wrong experimental refusal") as calls:
                    calls["experimental"]["attempts"] = proof["attempts"]
                with self.edit(case, "wrong experimental refusal") as calls:
                    calls["experimental"]["report"]["result"]["status"] = "verified-full"
                with self.edit(case, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["report"]["passed"] = True
                with self.edit(case, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["exit"] = 15
                with self.edit(case, "wrong experimental refusal") as calls:
                    calls["experimental"]["exit"] = 150

    def test_crossed_targets_and_reused_requests(self) -> None:
        for case, (request, _) in self.samples.items():
            other = JUMP if case.model == TOGGLE else TOGGLE
            with self.edit(case, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["model"] = other
            with self.edit(case, "wrong experimental envelope") as calls:
                calls["experimental"]["report"]["model"] = other
            if request is None:
                continue
            # Transplant a different source, then just its digest in both
            # the receipt and log, leaving the reported verdict unchanged.
            donor = Case("require" if case.form == "else" else "else", case.model)
            old_request, stale = self.samples[donor]
            with self.edit(case, "wrong source") as calls:
                calls["experimental"] = stale["experimental"]
            with self.edit(case, "wrong checked result") as calls:
                calls["experimental"]["report"]["result"]["receipt"]["request"] = old_request
                for attempt in calls["experimental"]["attempts"]:
                    attempt["request"] = old_request
            with self.edit(case, "attempt for another request") as calls:
                calls["experimental"]["attempts"][-1]["model"] = other
            with self.edit(case, "attempt for another request") as calls:
                calls["experimental"]["attempts"][-1]["request"] = old_request

    def test_audit_and_replay_of_the_actual_verdict(self) -> None:
        for case, (request, _) in self.samples.items():
            if request is None:
                continue
            for stage in ("audit", "replay"):
                with self.edit(case, f"invalid {stage} process count") as calls:
                    del calls["experimental"]["attempts"][-1][stage]
                for count in (0, True):
                    with self.edit(case, f"invalid {stage} process count") as calls:
                        calls["experimental"]["attempts"][-1][stage]["processes"] = count
            with self.edit(case, "wrong audit route") as calls:
                calls["experimental"]["attempts"][-1]["route"] = "unrelated"

    def test_projected_success_and_stale_jump(self) -> None:
        for form in ("else", "require"):
            with self.edit(Case(form, TOGGLE), "wrong checked result") as calls:
                result = calls["experimental"]["report"]["result"]
                result.update(status="verified-projected", scope=dict(omitted=[["invariants", 2]],
                                                                      pending=[], constraints=[]))
                calls["experimental"]["attempts"][-1].update(status=result["status"],
                                                             omitted=result["scope"]["omitted"])
            jump = Case(form, JUMP)
            with self.edit(jump, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["trace"][1]["state"]["n"] = 1
            with self.edit(jump, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["trace"][1]["action"] = "State::toggle"
            with self.edit(jump, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["outcome"]["name"] = "State::other"
            for slot in (1, False):
                with self.edit(jump, "wrong checked result") as calls:
                    calls["experimental"]["report"]["result"]["failure"]["predicateFalse"]["slot"] = slot

    def test_initial_deadlock_cannot_be_a_self_loop(self) -> None:
        for model in (TOGGLE, JUMP):
            case = Case("disabled", model)
            with self.edit(case, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["generated"] += 1
            with self.edit(case, "wrong ordinary evidence") as calls:
                action = "State::jump" if case.jump else "State::toggle"
                calls["ordinary"]["report"]["trace"].append(dict(action=action, args=[], state=dict(n=0)))
            with self.edit(case, "wrong checked result") as calls:
                calls["experimental"]["report"]["result"]["failure"] = dict(predicateFalse=dict(slot=0))


if __name__ == "__main__":
    unittest.main()
