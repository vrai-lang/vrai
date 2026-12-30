"""Offline qualified callback controls. No checker or matrix registration."""
from contextlib import redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import sys
import unittest
from unittest.mock import patch

from cases import DUMPS, FLAGS, HERE
from inventory import require
import run


ENTRY = str(HERE / "sequence_functions.spock")


def examples() -> dict:
    # Reuse the archived shape of a single-invariant toggle/jump pair.
    # These synthetic requests are only for exercising the validator.
    pair = json.loads((HERE / "evidence.json").read_text())["cases"]["option.present"]
    cases = {}
    for name in ("small_entries", "has_small", "increment_entries"):
        for suffix, case in zip(("ok", "bad"), deepcopy(pair), strict=True):
            model = f"{name}_{suffix}"
            case["command"][2] = ENTRY
            case["command"][4] = model
            case["files"] = {ENTRY: run.digest(ENTRY)}
            if suffix == "bad":
                case["stock"][1]["outcome"]["name"] = "State::" + name
            record = case["answer"][1]
            attempt, = case["attempts"]
            record["model"] = attempt["model"] = model
            record["result"]["receipt"]["request"] = attempt["request"] = sha256(model.encode()).hexdigest()
            cases[model] = case
    return cases


def simulate(cases: dict) -> None:
    """Exercise run.collect, replacing only the dumper and CLI processes."""
    from qualified_sequence import controls

    seen = []

    def invoke(command):
        if command[0] in DUMPS:
            require(command[1:] == [ENTRY], "wrong dumper input")
            return [0, dict(entry=ENTRY, files=[dict(path=ENTRY)], lowered=dict.fromkeys(cases))]
        model = command[4]
        case = cases[model]
        if command == case["command"] + ["--json", "--no-cache"]:
            return case["stock"]
        require(command == case["command"] + FLAGS, "wrong certificate command")
        log = Path(os.environ["SPOCK_SOURCE_COSTS"])
        require(log.read_text() == "", "stale attempt log")
        with log.open("w") as stream:
            for attempt in case["attempts"]:
                raw = attempt | {k: dict(processes=attempt[k]) for k in ("audit", "replay")}
                print(json.dumps(raw), file=stream)
        seen.append(model)
        return case["answer"]

    with patch.object(run, "invoke", invoke), redirect_stdout(StringIO()):
        controls()
    require(sorted(seen) == sorted(cases), "did not collect each model exactly once")


def validate(cases: dict, collect: bool = False, observe: str | None = None) -> None:
    # As in test_retry_scope, keep the mutations in the optimized interpreter
    # and isolate the assertion-dependent corpus validator in a normal child.
    if sys.flags.optimize:
        proc = subprocess.run([sys.executable, "-B", "-E", __file__, "--validate"],
                              input=json.dumps([cases, collect, observe]), capture_output=True, text=True, check=True)
        error = json.loads(proc.stdout)
        if error is not None:
            raise ValueError(error)
    elif observe is not None:
        from validate import observation
        result = observation(cases[observe], ENTRY, observe)
        require(result["status"] == "verified-projected", "expected projected observation")
    elif collect:
        simulate(cases)
    else:
        from qualified_sequence import check
        check(cases)


class QualifiedSequence(unittest.TestCase):
    def setUp(self):
        self.cases = examples()
        self.bad = self.cases["increment_entries_bad"]
        self.result = self.bad["answer"][1]["result"]

    def test_all_six_bindings(self):
        validate(self.cases)
        validate(self.cases, collect=True)

    def test_complete_set(self):
        with self.assertRaisesRegex(ValueError, "missing or unexpected model"):
            validate(self.cases | {"extra": self.bad})
        del self.cases["has_small_ok"]
        with self.assertRaisesRegex(ValueError, "missing or unexpected model"):
            validate(self.cases)

    def test_switched_callback(self):
        self.bad["stock"][1]["outcome"]["name"] = "State::has_small"
        with self.assertRaisesRegex(ValueError, "wrong ordinary verdict"):
            validate(self.cases)

    def test_stale_source(self):
        self.bad["files"][ENTRY] = "a" * 64
        with self.assertRaisesRegex(ValueError, "stale source"):
            validate(self.cases)

    def test_toggle_must_be_fully_checked(self):
        good = self.cases["small_entries_ok"]
        with patch.dict(good["stock"][1], unchecked=["State::small_entries"]):
            with self.assertRaisesRegex(ValueError, "wrong ordinary verdict"):
                validate(self.cases)
        result = good["answer"][1]["result"]
        result.update(status="verified-projected", scope=dict(constraints=[], omitted=[], pending=[]))
        good["attempts"][0]["status"] = result["status"]
        self.assertEqual(good["attempts"][0]["reason"], "-")
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            validate(self.cases)

    def test_toggle_rejects_audited_projection(self):
        model = "small_entries_ok"
        good = self.cases[model]
        result = good["answer"][1]["result"]
        result.update(status="verified-projected",
                      scope=dict(constraints=[], omitted=[["properties", 3]], pending=[]))
        good["attempts"][0].update(status=result["status"], reason="projected: properties@3")

        validate(self.cases, observe=model)
        with self.assertRaisesRegex(ValueError, "wrong verdict"):
            validate(self.cases)

    def test_swapped_successes(self):
        a, b = self.cases["small_entries_ok"], self.cases["has_small_ok"]
        a["answer"], b["answer"] = b["answer"], a["answer"]
        a["attempts"], b["attempts"] = b["attempts"], a["attempts"]
        with self.assertRaisesRegex(ValueError, "wrong envelope"):
            validate(self.cases)

    def test_swapped_requests(self):
        other = self.cases["has_small_bad"]["answer"][1]["result"]["receipt"]
        receipt = self.result["receipt"]
        receipt["request"], other["request"] = other["request"], receipt["request"]
        with self.assertRaisesRegex(ValueError, "attempt for another request"):
            validate(self.cases)

    def test_duplicate_or_empty_request_even_with_matching_audit(self):
        duplicate = self.cases["small_entries_ok"]["attempts"][0]["request"]
        for request, reason in ((duplicate, "reused request"), ("0" * 64, "empty request")):
            self.result["receipt"]["request"] = self.bad["attempts"][0]["request"] = request
            with self.subTest(reason=reason), self.assertRaisesRegex(ValueError, reason):
                validate(self.cases)

    def test_exact_failure_slot(self):
        for target in (dict(index=0), dict(slot=0, index=1), dict(slot=1), dict(slot=False)):
            self.result["failure"]["predicateFalse"] = target
            with self.subTest(target=target), self.assertRaisesRegex(
                    (AssertionError, ValueError), "wrong failure|no such failure"):
                validate(self.cases)

    def test_only_the_jump_to_two(self):
        trace = self.bad["stock"][1]["trace"]
        for index, change in ((1, dict(state=dict(n=1))), (0, dict(state=dict(n=False))),
                              (1, dict(action="State::toggle"))):
            with self.subTest(change=change), patch.dict(trace[index], change):
                with self.assertRaisesRegex(ValueError, "wrong ordinary trace"):
                    validate(self.cases)
        self.bad["stock"][1]["back_to"] = 0
        with self.assertRaisesRegex(ValueError, "unexpected loop"):
            validate(self.cases)

    def test_retry_process_counts(self):
        for model in ("small_entries_ok", "increment_entries_bad"):
            case = self.cases[model]
            final, = case["attempts"]
            retry = dict(final, status="unverified", statement="-", route="whole", reason="timeout",
                         audit=0, replay=0)
            with patch.dict(case, attempts=[retry, final]):
                validate(self.cases, collect=True)
                for key in ("audit", "replay"):
                    for count in (False, -1, 1.0):
                        with self.subTest(model=model, key=key, count=count), patch.dict(retry, {key: count}):
                            with self.assertRaisesRegex(ValueError, f"{model}: invalid {key} process count"):
                                validate(self.cases, collect=True)

    def test_multiple_retries_check_each_position(self):
        final, = self.bad["attempts"]
        first = dict(final, status="unverified", statement="-", route="proposed", reason="timeout",
                     audit=0, replay=0)
        second = dict(first, route="whole", audit=1, replay=2)
        self.bad["attempts"] = [first, second, final]
        validate(self.cases, collect=True)
        for attempt in (first, second):
            with self.subTest(route=attempt["route"]), patch.dict(attempt, replay=False):
                with self.assertRaisesRegex(ValueError, "invalid replay process count"):
                    validate(self.cases, collect=True)

    def test_earlier_attempt_cannot_supply_the_final_audit(self):
        good = self.cases["has_small_ok"]
        success, = good["attempts"]
        timeout = dict(success, status="unverified", statement="-", route="whole", reason="timeout")
        good["attempts"] = [timeout, success]
        validate(self.cases, collect=True)
        for key in ("audit", "replay"):
            failed = success | {key: 0}
            for earlier, reason in ((timeout, "audit mismatch"), (success, "multiple verdicts")):
                good["attempts"] = [earlier, failed]
                with self.subTest(key=key, earlier=earlier["status"]), self.assertRaisesRegex(ValueError, reason):
                    validate(self.cases, collect=True)

    def test_matching_final_audit(self):
        final, = self.bad["attempts"]
        for change in (dict(audit=True), dict(replay=True), dict(audit=0), dict(replay=0),
                       dict(route="whole"), dict(statement="ComposeStatementV11.Claim")):
            with self.subTest(change=change), patch.dict(final, change):
                with self.assertRaisesRegex(ValueError, "audit mismatch"):
                    validate(self.cases)
        self.bad["attempts"].append(dict(final, status="unverified"))
        with self.assertRaisesRegex(ValueError, "multiple verdicts"):
            validate(self.cases)

    def test_attempt_model(self):
        self.bad["attempts"][0]["model"] = "has_small_bad"
        with self.assertRaisesRegex(ValueError, "attempt for another request"):
            validate(self.cases)
        with self.assertRaisesRegex(ValueError, "attempt for another request"):
            validate(self.cases, collect=True)

    def test_checked_states_and_exits_are_counts(self):
        for count in (True, 1):
            self.result["states"] = count
            with self.subTest(count=count), self.assertRaisesRegex(
                    (AssertionError, ValueError), "wrong counterexample|without a replayed trace"):
                validate(self.cases)
        self.result["states"] = 2
        self.bad["stock"][0] = True
        with self.assertRaisesRegex(ValueError, "wrong ordinary verdict"):
            validate(self.cases)

    def test_optimized_entry_stops_before_collection(self):
        for flags, env in [(["-OO"], os.environ), ([], dict(os.environ, PYTHONOPTIMIZE="2"))]:
            proc = subprocess.run([sys.executable, "-B", *flags, HERE / "qualified_sequence.py"],
                                  env=env, capture_output=True, text=True)
            self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                             (1, "", "corpus checks require assertions\n"))


if __name__ == "__main__":
    if sys.argv[1:] == ["--validate"]:
        try:
            validate(*json.load(sys.stdin))
        except (AssertionError, ValueError) as error:
            print(json.dumps(str(error)))
        else:
            print("null")
    else:
        unittest.main()
