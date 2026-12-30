"""Offline mutations of the experimental grade controls, with synthetic CLI responses."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
import sys
import unittest
from unittest.mock import patch

import grades


OK = {"kind": "ok", "name": None}
EMPTY = {"kind": "empty_init", "name": None}
DEADLOCK = {"kind": "deadlock", "name": None}
SMALL = {"kind": "invariant", "name": "State::small"}
EVEN = {"kind": "invariant", "name": "State::even"}
BOUNDED = {"kind": "property", "name": "State::bounded"}
UNIT = {"kind": "step_property", "name": "State::unit"}
POSITIVE = {"kind": "assumption", "name": "positive"}
ASSUMPTIONS = grades.PAIRS / "last/assumptions.spock"


def label(target):
    return target["kind"] + (f'({target["name"]})' if target["name"] else "")


def responses(ordinary, raw, graded):
    # Only the external command is replaced. Select by flags so a missing
    # ungraded comparison cannot accidentally consume a graded response.
    outputs = {("--json", "--no-cache"): ordinary, tuple(grades.FLAGS): raw,
               (*grades.FLAGS, grades.GRADE): graded}
    return patch.object(grades, "check", lambda source, model, *args: outputs[args])


def report(actual, matched):
    outcome = {k: v for k, v in actual.items() if v is not None}
    return int(not matched), {"outcome": outcome, "unchecked": []}


def proof(expected, actual, matched, setting=None, index=0):
    return {"statement": "GradeStatementV11.Claim", "request": "request",
            "slot": index if setting in ("invariants", "inductive", "step_properties", "assumptions") else None,
            "grade": {"position": 3, "expected": expected, "actual": actual, "matched": matched,
                      "setting": setting, "occurrence": {"position": 2, "index": index} if setting else None}}


def certificate(failure=None):
    result = {"status": "verified-projected" if failure is None else "refuted",
              "receipt": {"request": "request"},
              "scope": {"omitted": [["expect", 3]], "pending": [], "constraints": []}}
    if failure is not None:
        result.update(failure=failure, states=2)
    return {"experimental": True, "unsigned": True, "result": result}


def false_assumption(expect_position):
    return {"result": {"status": "assumptions-refuted", "failure": {"false": 0},
                       "receipt": {"request": "request", "statement": "AssumeStatementV11.Claim"},
                       "omitted": [["expect", expect_position]],
                       "assumptions": [{"position": 1, "index": 0, "name": "positive"}]}}


def assumption_grade(expected, matched):
    grade = proof(expected, POSITIVE, matched, "assumptions")
    grade["grade"]["position"] = 2
    grade["grade"]["occurrence"]["position"] = 1
    return grade


def empty_replies():
    replies = {}
    for model, matched in [("empty_bad", True), ("empty_ok", False)]:
        request = ("a" if matched else "b") * 64
        ordinary = dict(spec=str(grades.EXPECT), model=model, expected="empty_init",
                        expectation_matched=matched, unchecked=[], trace=[])
        if matched:
            ordinary.update(outcome=dict(kind="error", cause="empty_init", message="opaque", location=None),
                            generated=0, distinct=0, depth=0, distinct_by_depth=[])
            result = dict(status="unverified", reason="opaque", scope=None)
        else:
            ordinary.update(outcome=dict(kind="ok"), generated=3, distinct=2, depth=2, distinct_by_depth=[1, 2])
            result = dict(status="verified-projected", semantics="v1.1", engine="finite",
                          scope=dict(omitted=[["expect", 2]], constraints=[], pending=[]),
                          receipt=dict(statement="SourceStatementV11.Claim", request=request),
                          omissions=[dict(setting=["expect", 2], reason={"test-expectation": "empty_init"})])
        raw = dict(model=model, result=result, unsigned=True, experimental=True)
        test = proof(EMPTY, EMPTY if matched else OK, matched)
        test["request"] = request
        test["grade"]["position"] = 2
        code = 15 if matched else 0
        replies[model] = {
            ("--json", "--no-cache"): (int(not matched), dict(ordinary, passed=matched)),
            ("--json", "--no-cache", "--ignore-expect"): (150 if matched else 0, dict(ordinary, passed=not matched)),
            tuple(grades.FLAGS): (code, raw),
            (*grades.FLAGS, grades.GRADE): (code, dict(deepcopy(raw), test_grade=test)),
        }
    return replies


class GradeControls(unittest.TestCase):
    def test_empty_pair_keeps_unverified_match_and_projected_mismatch(self):
        replies = empty_replies()
        with redirect_stdout(StringIO()), patch.object(grades, "check", lambda source, model, *args: replies[model][args]):
            grades.empty_controls()

    def test_empty_pair_rejects_an_ambiguous_error_stale_proof_or_changed_exit(self):
        for change in ("generated", "distinct", "depth", "boolean", "frontier", "cause", "unchecked",
                       "exit", "ordinary", "receipt", "status", "stale", "slot", "position", "missing",
                       "success", "success_pending", "ignored"):
            replies = empty_replies()
            flags = (*grades.FLAGS, grades.GRADE)
            calls = replies["empty_bad"]
            raw, answer = calls[tuple(grades.FLAGS)][1], calls[flags][1]
            ordinary = calls["--json", "--no-cache"][1]
            success = replies["empty_ok"][flags][1]
            if change in ("generated", "distinct", "depth"):
                ordinary[change] = 1
            elif change == "boolean":
                ordinary["generated"] = False
            elif change == "frontier":
                ordinary["distinct_by_depth"] = [0]
            elif change == "cause":
                ordinary["outcome"]["cause"] = "undefined"
            elif change == "unchecked":
                ordinary["unchecked"] = ["duty"]
            elif change == "exit":
                calls[flags] = (0, answer)
            elif change == "ordinary":
                ordinary["passed"] = False
            elif change == "ignored":
                calls["--json", "--no-cache", "--ignore-expect"] = (0, ordinary)
            elif change == "receipt":
                for record in (raw, answer):
                    record["result"]["receipt"] = success["result"]["receipt"]
            elif change == "status":
                raw["result"]["status"] = answer["result"]["status"] = "verified-projected"
            elif change == "stale":
                answer["test_grade"]["request"] = success["test_grade"]["request"]
            elif change == "slot":
                answer["test_grade"]["slot"] = 0
            elif change == "position":
                answer["test_grade"]["grade"]["position"] = 3
            elif change == "missing":
                del answer["test_grade"]
            elif change == "success":
                success["test_grade"]["grade"]["matched"] = True
            elif change == "success_pending":
                for reply in (success, replies["empty_ok"][tuple(grades.FLAGS)][1]):
                    reply["result"]["scope"]["pending"] = ["unproved"]
            with (self.subTest(change=change), redirect_stdout(StringIO()),
                  patch.object(grades, "check", lambda source, model, *args: replies[model][args]),
                  self.assertRaises(ValueError)):
                grades.empty_controls()

    def test_stateful_pairs(self):
        for source, stem, expected, actual, setting, failure in [
            (grades.EXPECT, "success", OK, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            (grades.DEADLOCK, "live", DEADLOCK, DEADLOCK, None, "deadlock"),
            (grades.EXPECT, "invariant", SMALL, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            (grades.EXPECT, "property", BOUNDED, BOUNDED, "properties",
             {"propertyFalse": {"position": 2, "index": 0}}),
            (grades.EXPECT, "step", UNIT, UNIT, "step_properties", {"stepPropertyFalse": {"slot": 0}}),
        ]:
            for suffix, code, outcome, duty, witness in [
                ("_ok", 0, OK, None, None), ("_bad", 1, actual, setting, failure),
            ]:
                model = stem + suffix
                with self.subTest(model=model):
                    self.assertIn(f"model {model} ", source.read_text())
                    matched = expected == outcome
                    raw = certificate(witness)
                    answer = dict(deepcopy(raw), test_grade=proof(expected, outcome, matched, duty))
                    with responses(report(outcome, matched), (code, raw), (code, answer)):
                        grades.graded(source, model, label(expected), label(outcome), matched)
                        answer["test_grade"]["grade"]["matched"] = not matched
                        with self.assertRaises(ValueError):
                            grades.graded(source, model, label(expected), label(outcome), matched)

    def test_only_grade_metadata_changes_on_the_same_failure(self):
        predicate = certificate({"predicateFalse": {"slot": 0}})
        step = certificate({"stepPropertyFalse": {"slot": 0}})
        step["result"]["step_properties"] = {"position": 7, "names": ["unit"]}
        prop = certificate({"propertyFalse": {"position": 11, "index": 1}})
        inductive = certificate({"predicateFalse": {"slot": 2}})
        inductive["result"]["inductive"] = {"position": 6, "names": ["even", "small"]}
        assumption = false_assumption(3)

        # Inherited settings need not precede expect. A new inductive predicate
        # can have a different raw slot and index in the written list.
        for raw, actual, setting, slot, position, index, mutations in [
            (predicate, SMALL, "invariants", 0, 8, 0,
             [("setting", "step_properties"), ("setting", "inductive"), ("slot", 1),
              ("slot", False), ("index", 1), ("index", 0.0), ("position", False)]),
            (step, UNIT, "step_properties", 0, 7, 0,
             [("setting", "invariants"), ("slot", 1), ("slot", 0.0), ("index", False), ("position", 2)]),
            (prop, BOUNDED, "properties", None, 11, 1,
             [("setting", "step_properties"), ("slot", 1), ("position", 2), ("position", 11.0),
              ("index", 0), ("index", True), ("expect", 3.0)]),
            (inductive, SMALL, "inductive", 2, 6, 1,
             [("setting", "invariants"), ("slot", 1), ("position", 2), ("index", 0)]),
            (assumption, POSITIVE, "assumptions", 0, 1, 0,
             [("setting", "properties"), ("slot", 1), ("index", 1), ("position", True)]),
        ]:
            good = proof(actual, actual, True, setting, index)
            good["slot"] = slot
            good["grade"]["occurrence"]["position"] = position
            source = ASSUMPTIONS if actual == POSITIVE else grades.EXPECT
            answer = dict(deepcopy(raw), test_grade=good)
            with responses(report(actual, True), (1, raw), (1, answer)):
                grades.graded(source, setting, label(actual), label(actual), True)
                for field, value in mutations:
                    with self.subTest(setting=setting, field=field, value=value):
                        changed = deepcopy(good)
                        grade = changed["grade"]
                        if field == "expect":
                            grade["position"] = value
                        else:
                            owner = {"slot": changed, "setting": grade}.get(field, grade["occurrence"])
                            owner[field] = value
                        answer["test_grade"] = changed
                        reason = "expect position" if field == "expect" else "grade disagrees with raw failure"
                        with self.assertRaisesRegex(ValueError, reason):
                            grades.graded(source, setting, label(actual), label(actual), True)

    def test_matching_raw_responses_must_identify_the_actual_failure(self):
        for actual, setting, failure in [
            (SMALL, "invariants", {"stepPropertyFalse": {"slot": 0}}),
            (SMALL, "invariants", {"predicateFalse": {"slot": False}}),
            (SMALL, "invariants", {"predicateFalse": {"slot": 0.0}}),
            (SMALL, "invariants", {"predicateFault": {"slot": 0}}),
            (BOUNDED, "properties", {"propertyFalse": {"position": 2, "index": False}}),
            (BOUNDED, "properties", {"propertyFalse": {"position": 2.0, "index": 0}}),
        ]:
            raw = certificate(failure)
            answer = dict(deepcopy(raw), test_grade=proof(actual, actual, True, setting))
            with self.subTest(failure=failure), responses(report(actual, True), (1, raw), (1, answer)):
                with self.assertRaisesRegex(ValueError, "grade disagrees with raw failure"):
                    grades.graded(grades.EXPECT, setting, label(actual), label(actual), True)

    def test_swapping_named_targets_keeps_the_jump_witness(self):
        # The two/swapped models in grades.controls jump 0 -> 2. Both names
        # are listed, but only small (invariant 0) fails on that edge.
        raw = certificate({"predicateFalse": {"slot": 0}})
        raw["result"]["scope"]["omitted"] = [["expect", 4]]
        raw["result"]["step_properties"] = {"names": ["moves"], "position": 3}
        for model, expected, matched in [("two", SMALL, True), ("swapped", EVEN, False)]:
            with self.subTest(model=model):
                raw["result"]["receipt"]["request"] = model
                grade = proof(expected, SMALL, matched, "invariants")
                grade["request"] = model
                grade["grade"]["position"] = 4
                answer = dict(deepcopy(raw), test_grade=grade)
                with responses(report(SMALL, matched), (1, raw), (1, answer)):
                    grades.graded(grades.EXPECT, model, label(expected), label(SMALL), matched)
                    grade["grade"]["expected"] = SMALL if expected == EVEN else EVEN
                    with self.assertRaises(ValueError):
                        grades.graded(grades.EXPECT, model, label(expected), label(SMALL), matched)

    def test_later_even_proof_cannot_grade_an_earlier_small_failure(self):
        # Separate branches as in earlier_small_withholds_a_kernel_proof_of_even:
        # Spock stops at initial 2, while the other branch reaches 0 -> 1.
        raw = certificate({"predicateFalse": {"slot": 1}})
        answer = dict(deepcopy(raw), test_grade=proof(EVEN, EVEN, True, "invariants", 1))
        with responses(report(EVEN, True), (1, raw), (1, answer)):
            grades.graded(grades.EXPECT, "both", label(EVEN), label(EVEN), True)
        first = report(SMALL, False)
        with responses(first, (1, raw), (1, answer)):
            with self.assertRaises(ValueError):
                grades.graded(grades.EXPECT, "both", label(EVEN), label(SMALL), False)
            with self.assertRaises(ValueError):
                grades.open_grade(grades.EXPECT, "both", "refuted")
        with responses(first, (1, raw), (1, deepcopy(raw))):
            self.assertEqual(grades.open_grade(grades.EXPECT, "both", "refuted"), raw["result"])

        # A bare expectation matches either outcome. Only the first name differs.
        bare = {"kind": "invariant", "name": None}
        answer["test_grade"] = proof(bare, EVEN, True, "invariants", 1)
        with responses(report(SMALL, True), (1, raw), (1, answer)), self.assertRaises(ValueError):
            grades.graded(grades.EXPECT, "both", "invariant", label(SMALL), True)

    def test_unchecked_or_error_outcome_cannot_grade(self):
        raw = certificate()
        answer = dict(raw, test_grade=proof(OK, OK, True))
        for ordinary in [{"outcome": {"kind": "ok"}, "unchecked": ["properties"]},
                         {"outcome": {"kind": "error"}, "unchecked": []}]:
            with self.subTest(ordinary=ordinary), responses((0, ordinary), (0, raw), (0, answer)):
                with self.assertRaises(ValueError):
                    grades.graded(grades.EXPECT, "success_ok", "ok", "ok", True)

    def test_matching_replies_must_have_the_status_and_exit_for_the_outcome(self):
        false = false_assumption(3)
        checked = deepcopy(false)
        del checked["result"]["failure"]
        checked["result"]["status"] = "assumptions-checked"
        for source, model, raw, expected, actual, setting, code, wrong in [
            (grades.EXPECT, "invariant_bad", certificate({"predicateFalse": {"slot": 0}}),
             SMALL, SMALL, "invariants", 1, "assumptions-refuted"),
            (ASSUMPTIONS, "false_named", false, POSITIVE, POSITIVE, "assumptions", 1, "refuted"),
            (grades.EXPECT, "success_ok", certificate(), OK, OK, None, 0, "unverified"),
            (grades.EXPECT, "invariant_ok", certificate(), SMALL, OK, None, 0, "assumptions-checked"),
            (ASSUMPTIONS, "named", checked, POSITIVE, OK, None, 0, "verified-projected"),
        ]:
            matched = expected == actual
            ordinary = report(actual, matched)
            grade = proof(expected, actual, matched, setting)
            if setting == "assumptions":
                grade["grade"]["occurrence"]["position"] = 1
            args = source, model, label(expected), label(actual), matched
            with self.subTest(model=model):
                answer = dict(deepcopy(raw), test_grade=grade)
                with responses(ordinary, (code, raw), (code, answer)):
                    grades.graded(*args)
                with responses(ordinary, (1 - code, raw), (1 - code, answer)), self.assertRaises(ValueError):
                    grades.graded(*args)
                changed = deepcopy(raw)
                changed["result"]["status"] = wrong
                with responses(ordinary, (code, changed), (code, dict(deepcopy(changed), test_grade=grade))):
                    with self.assertRaises(ValueError):
                        grades.graded(*args)

    def test_grade_cannot_change_raw_response_or_exit(self):
        raw = certificate({"predicateFalse": {"slot": 0}})
        for change in ("exit", "states", "unsigned", "request", "omission"):
            with self.subTest(change=change):
                answer = dict(deepcopy(raw), test_grade=proof(SMALL, SMALL, True, "invariants"))
                result = answer["result"]
                if change == "states":
                    result["states"] = 3
                elif change == "unsigned":
                    answer["unsigned"] = 1  # compares equal to True in Python
                elif change == "request":
                    result["receipt"]["request"] = answer["test_grade"]["request"] = "other"
                elif change == "omission":
                    result["scope"]["omitted"][0][1] = answer["test_grade"]["grade"]["position"] = 4
                # A matched ordinary test exits zero. Its raw refutation must still exit one.
                with responses(report(SMALL, True), (0 if change == "exit" else 1, raw), (1, answer)):
                    with self.assertRaisesRegex(ValueError, "raw"):
                        grades.graded(grades.EXPECT, "invariant_bad", label(SMALL), label(SMALL), True)

    def test_withholding_preserves_sibling_omissions_and_error_exit(self):
        sibling = certificate({"predicateFalse": {"slot": 0}})
        sibling["result"]["scope"]["omitted"] = [["expect", 4], ["properties", 5]]
        dropped = deepcopy(sibling)
        dropped["result"]["scope"]["omitted"].pop()
        error = {"result": {"status": "unverified", "reason": "no initial state was generated"}}
        for model, code, raw, changed in [
            ("sibling", 1, sibling, (1, dropped)),
            ("empty_bad", 15, error, (0, error)),
        ]:
            with self.subTest(model=model):
                with responses(None, (code, raw), (code, deepcopy(raw))):
                    grades.open_grade(grades.EXPECT, model, raw["result"]["status"])
                with responses(None, (code, raw), changed), self.assertRaisesRegex(ValueError, "raw"):
                    grades.open_grade(grades.EXPECT, model)

    def test_matching_raw_replies_must_bind_the_false_assumption(self):
        raw = false_assumption(2)
        grade = assumption_grade(POSITIVE, True)
        ordinary = report(POSITIVE, True)
        args = ASSUMPTIONS, "false_named", label(POSITIVE), label(POSITIVE), True
        with responses(ordinary, (1, raw), (1, dict(deepcopy(raw), test_grade=grade))):
            grades.graded(*args)

        for field, value in [
            ("name", "divides"), ("name", "Other::positive"), ("assumptions", None),
            ("assumptions", [{"position": 1, "index": 0, "name": "divides"},
                             {"position": 1, "index": 1, "name": "positive"}]),
            ("false", 1), ("false", False), ("position", 2), ("position", True),
            ("index", 1), ("index", False), ("statement", "SourceStatementV11.Claim"),
        ]:
            with self.subTest(field=field, value=value):
                changed = deepcopy(raw)
                result = changed["result"]
                if value is None:
                    del result["assumptions"]
                elif field == "assumptions":
                    result["assumptions"] = value
                else:
                    owner = {"false": result["failure"], "statement": result["receipt"]}
                    owner.get(field, result["assumptions"][0])[field] = value
                answer = dict(deepcopy(changed), test_grade=grade)
                with responses(ordinary, (1, changed), (1, answer)):
                    with self.assertRaisesRegex(ValueError, "grade disagrees with raw failure"):
                        grades.graded(*args)

    def test_false_assumption_binds_actual_even_for_bare_or_mismatched_expectations(self):
        raw = false_assumption(2)
        divides = {"kind": "assumption", "name": "divides"}
        bare = {"kind": "assumption", "name": None}
        for model, expected, matched in [("false_bare", bare, True), ("first", divides, False)]:
            record = deepcopy(raw)
            if model == "first":
                record["result"]["assumptions"].append({"position": 1, "index": 1, "name": "divides"})
            grade = assumption_grade(expected, matched)
            answer = dict(deepcopy(record), test_grade=grade)
            with self.subTest(model=model), responses(report(POSITIVE, matched), (1, record), (1, answer)):
                grades.graded(ASSUMPTIONS, model, label(expected), label(POSITIVE), matched)

    def test_assumption_grades_are_stateless_and_false_is_distinct_from_fault(self):
        grade = assumption_grade(POSITIVE, True)
        fault = false_assumption(2)
        fault["result"]["failure"] = {"undefined": 0}
        rejected = {"result": {"status": "unverified", "reason": "assumption 0 is false"}}
        for model, code, record in [("fault", 1, fault), ("stateful", 0, certificate()),
                                    ("rejected", 15, rejected)]:
            with self.subTest(model=model):
                with responses(None, (code, record), (code, deepcopy(record))):
                    grades.open_grade(ASSUMPTIONS, model, record["result"]["status"])
                leak = dict(record, test_grade=grade)
                with responses(None, (code, record), (code, leak)), self.assertRaises(ValueError):
                    grades.open_grade(ASSUMPTIONS, model)


if __name__ == "__main__":
    if not __debug__:
        sys.exit("grade controls require unoptimized Python")
    unittest.main(verbosity=2)
