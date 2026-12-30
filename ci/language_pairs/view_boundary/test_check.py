"""Check source isolation, then challenge the installed CLI's actual replies."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from collections.abc import Iterator
from contextlib import contextmanager
from copy import deepcopy
import os
from pathlib import Path
import subprocess
import unittest

from ci.language_pairs.view_boundary import check
from ci.language_pairs.view_boundary.check import JUMP, MODELS, TOGGLE, Variant


class Sources(unittest.TestCase):
    def test_twin_changes_only_key_and_jump(self) -> None:
        original = Path(check.ENTRY).read_bytes()
        self.assertEqual(Variant(False, True).source(), original)
        twin = Variant(True, True).source()
        key = b"fn key(self) -> Int { self.n / 2 }"
        jump = b"action jump(self) -> State { State { n: (self.n + 1) % 3 } }"
        self.assertEqual(twin.count(key), 1)
        self.assertEqual(twin.count(jump), 1)
        restored = twin.replace(key, b"fn key(self) -> Int { self.n + 1 }")
        self.assertEqual(restored.replace(jump, b"action jump(self) -> State { State { n: 2 - self.n } }"),
                         original)

    def test_controls_remove_only_the_inherited_view(self) -> None:
        for colliding in (False, True):
            viewed = Variant(colliding, True).source()
            control = Variant(colliding, False).source()
            base = b"model viewed_ok { ..base; "
            self.assertIn(base + b"invariants = [State::small]; }", control)
            self.assertIn(b"model viewed_bad { ..viewed_ok; next = State::jump; }", control)
            self.assertNotIn(b"view =", control)
            self.assertEqual(control.replace(base, base + b"view = State::key; "), viewed)

    def test_optimized_scripts_refuse_before_collection(self) -> None:
        for name in ("check.py", "test_check.py"):
            for flags, level in ((["-O"], "0"), (["-OO"], "0"), ([], "2")):
                with self.subTest(name=name, flags=flags, level=level):
                    proc = subprocess.run([sys.executable, "-B", *flags, Path(__file__).with_name(name)],
                                          env=dict(os.environ, PYTHONOPTIMIZE=level), capture_output=True)
                    self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                     (1, b"", b"corpus checks require assertions\n"))
                    print(name, flags or "PYTHONOPTIMIZE=2", "refused", proc.returncode, flush=True)


class Installed(unittest.TestCase):
    @classmethod
    def setUpClass(cls) -> None:
        cls.samples = check.collect()
        cls.rejected = 0

    @classmethod
    def tearDownClass(cls) -> None:
        print("rejected mutations", cls.rejected, flush=True)

    @contextmanager
    def edit(self, variant: Variant, model: str, reason: str) -> Iterator[dict]:
        request, calls = self.samples[variant, model]
        changed = deepcopy(calls)
        with self.subTest(variant=variant, model=model, reason=reason):
            yield changed
            with self.assertRaisesRegex(ValueError, "^" + reason):
                check.validate(variant, model, request, changed)
            type(self).rejected += 1

    def test_all_sources_and_distinct_control_requests(self) -> None:
        self.assertEqual(set(self.samples), {(Variant(c, v), m) for c in (False, True)
                                             for v in (False, True) for m in MODELS})
        requests = set()
        for (variant, _), (request, calls) in self.samples.items():
            self.assertIn("--experimental-allow-projection", calls["experimental"]["command"])
            if variant.viewed:
                self.assertIsNone(request)
            else:
                self.assertIsNotNone(request)
                requests.add(request)
        self.assertEqual(len(requests), 4)

    def test_view_refusal_is_specific_and_precedes_any_audit(self) -> None:
        for colliding in (False, True):
            viewed, control = Variant(colliding, True), Variant(colliding, False)
            for model in MODELS:
                proof = self.samples[control, model][1]["experimental"]
                with self.edit(viewed, model, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["report"]["outcome"]["message"] = "could not load source"
                with self.edit(viewed, model, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["diagnostic"]["message"] = "unsupported symmetry"
                with self.edit(viewed, model, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["exit"] = 1
                with self.edit(viewed, model, "wrong view refusal") as calls:
                    calls["experimental"]["exit"] = 150
                for extra in (dict(reason="engine refused: no initial state was generated"),
                              dict(status="verified-full"), dict(status="verified-projected"),
                              dict(scope=dict(omitted=[], constraints=[], pending=[])),
                              dict(receipt=proof["report"]["result"]["receipt"]), dict(test_grade={})):
                    with self.edit(viewed, model, "wrong view refusal") as calls:
                        calls["experimental"]["report"]["result"].update(extra)
                with self.edit(viewed, model, "wrong view refusal") as calls:
                    del calls["experimental"]["report"]["result"]["scope"]
                with self.edit(viewed, model, "wrong experimental envelope") as calls:
                    calls["experimental"]["report"]["test_grade"] = {"matched": True}
                with self.edit(viewed, model, "unexpected attempt on viewed model") as calls:
                    calls["experimental"]["attempts"] = proof["attempts"]
                with self.edit(viewed, model, "unexpected attempt on viewed model") as calls:
                    calls["experimental"]["attempts"] = [dict(model=model, status="unverified")]
                with self.edit(viewed, model, "wrong ordinary evidence") as calls:
                    calls["ordinary"]["attempts"] = proof["attempts"]

    def test_full_and_projected_passes_cannot_clear_a_view(self) -> None:
        for colliding in (False, True):
            viewed, control = Variant(colliding, True), Variant(colliding, False)
            proof = self.samples[control, TOGGLE][1]["experimental"]
            for model in MODELS:
                # Keep the viewed source and command. Even the matching model name
                # and a consistent successful audit cannot establish this claim.
                for projected in (False, True):
                    with self.edit(viewed, model, "wrong view refusal") as calls:
                        call = calls["experimental"]
                        call.update(exit=0, attempts=deepcopy(proof["attempts"]))
                        result = deepcopy(proof["report"]["result"])
                        call["report"]["result"] = result
                        for attempt in call["attempts"]:
                            attempt["model"] = model
                        if projected:
                            scope = dict(omitted=[["view", 2]], constraints=[], pending=[])
                            result.update(status="verified-projected", scope=scope)
                            call["attempts"][-1].update(status="verified-projected", omitted=scope["omitted"],
                                                       reason="projected: view@2")
            with self.edit(control, TOGGLE, "wrong control verdict") as calls:
                calls["experimental"]["report"]["result"]["status"] = "verified-projected"

    def test_splices_fail_even_when_log_and_receipt_agree(self) -> None:
        for (variant, model), (request, _) in self.samples.items():
            if request is None:
                continue
            other, donor = self.samples[Variant(not variant.colliding, False), model]
            receipt = donor["experimental"]["report"]["result"]["receipt"]
            with self.edit(variant, model, "wrong source") as calls:
                calls["experimental"] = donor["experimental"]
            with self.edit(variant, model, "wrong control verdict") as calls:
                calls["experimental"]["report"]["result"]["receipt"] = receipt
            with self.edit(variant, model, "wrong control verdict") as calls:
                calls["experimental"]["report"]["result"]["receipt"]["request"] = other
                for attempt in calls["experimental"]["attempts"]:
                    attempt["request"] = other
            with self.edit(variant, model, "attempt for another request") as calls:
                calls["experimental"]["attempts"][-1]["request"] = other

    def test_verdict_needs_this_call_and_a_positive_replay_and_audit(self) -> None:
        for (variant, model), (request, _) in self.samples.items():
            with self.edit(variant, model, "wrong command") as calls:
                calls["experimental"]["command"].remove("--experimental-allow-projection")
            if request is None:
                continue
            with self.edit(variant, model, "missing attempts") as calls:
                calls["experimental"]["attempts"] = []
            with self.edit(variant, model, "wrong control audit") as calls:
                calls["experimental"]["attempts"][-1]["route"] = "other"
            with self.edit(variant, model, "audit mismatch") as calls:
                calls["experimental"]["attempts"][-1]["statement"] = "-"
            for stage in ("audit", "replay"):
                for count in (0, True, 1.0):
                    with self.edit(variant, model, f"invalid {stage} process count") as calls:
                        calls["experimental"]["attempts"][-1][stage]["processes"] = count
            with self.edit(variant, model, "wrong ordinary evidence") as calls:
                calls["ordinary"]["exit"] = bool(calls["ordinary"]["exit"])
            with self.edit(variant, model, "wrong control verdict") as calls:
                calls["experimental"]["exit"] = bool(calls["experimental"]["exit"])

    def test_concrete_witness_must_reach_two_by_the_right_path(self) -> None:
        for colliding in (False, True):
            control = Variant(colliding, False)
            with self.edit(control, JUMP, "wrong ordinary evidence") as calls:
                del calls["ordinary"]["report"]["trace"][1]
            with self.edit(control, JUMP, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["trace"][1]["action"] = "State::toggle"
            with self.edit(control, JUMP, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["trace"][0]["state"]["n"] = False
            with self.edit(control, JUMP, "wrong ordinary evidence") as calls:
                calls["ordinary"]["report"]["outcome"]["name"] = "State::unit"
            with self.edit(control, JUMP, "wrong control verdict") as calls:
                calls["experimental"]["report"]["result"]["states"] -= 1
            for slot in (1, False, 0.0):
                with self.edit(control, JUMP, "wrong control verdict") as calls:
                    calls["experimental"]["report"]["result"]["failure"]["predicateFalse"]["slot"] = slot


if __name__ == "__main__":
    unittest.main()
