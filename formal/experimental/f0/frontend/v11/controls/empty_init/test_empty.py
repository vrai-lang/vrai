"""Offline corruption controls for the CLI wire format. No Spock or Lean invocation."""
import sys

if not __debug__:
    sys.exit("corpus checks require assertions")

from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from dataclasses import replace
from hashlib import sha256
from io import StringIO
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
import unittest
from unittest.mock import patch

import check_empty as checks
from check_empty import CASES, Call, ENTRY, PROFILE, check_pair, ordinary

CASES_BY_NAME = {case.model: case for case in CASES}


def empty_report(generated: int = 0) -> Call:
    return Call(0, dict(spec=ENTRY, model="empty", expected="empty_init", passed=True,
                        expectation_matched=True, generated=generated, distinct=0, depth=0, distinct_by_depth=[],
                        outcome=dict(kind="error", cause="empty_init", message="opaque", location=None),
                        trace=[], unchecked=[]), [])


def admitted(model: str = "admitted", position: int = 2) -> Call:
    # Synthetic JSON at the untrusted process boundary, never exported as evidence.
    request = "a" * 64 if position == 2 else "c" * 64
    statement = "SourceStatementV11.Claim"
    setting = ["expect", position]
    result = dict(status="verified-projected", engine="finite", semantics="v1.1",
                  scope=dict(omitted=[setting], constraints=[], pending=[]),
                  omissions=[dict(setting=setting, reason={"test-expectation": "empty_init"})],
                  receipt=dict(request=request, statement=statement))
    answer = dict(experimental=True, unsigned=True, profile=PROFILE, model=model, result=result)
    rows = [dict(model=model, route=route, status="verified-projected", statement=statement,
                 request=request, reason="-", omitted=[setting], audit=dict(processes=1),
                 replay=dict(processes=1)) for route in ("proposed", "whole")]
    return Call(0, answer, rows)


def surface() -> dict:
    """Stand in for the dumpers' model headers only. These fixtures have no nested model entries."""
    items, lowered = [], {}
    source = (checks.ROOT / ENTRY).read_text()
    for name, body in re.findall(r"^model (\w+)\s*\{([^{}]*)\}", source, re.M):
        parent = re.search(r"\.\.(\w+)", body)
        entries = [dict(Set=dict(key=dict(text=k))) for k in re.findall(r"\b(\w+)\s*=", body)]
        items.append(dict(Model=dict(name=dict(text=name), base=dict(text=parent[1]) if parent else None,
                                     entries=entries)))
        lowered[name] = None
    return dict(entry=ENTRY, lowered=lowered, files=[dict(path=ENTRY, ast=dict(items=items))])


def check_surface(graph: dict, other: dict | None = None) -> None:
    replies = [subprocess.CompletedProcess([], 0, json.dumps(g)) for g in (graph, other or graph)]
    with patch.object(subprocess, "run", side_effect=replies):
        checks.fixtures()


def refusal(model: str, *, dispatched: bool, constrained: bool = False) -> Call:
    scope, rows = None, []
    if dispatched:
        scope = dict(constraints=[["constraints", 3]] if constrained else [], omitted=[["expect", 2]], pending=[])
        rows = [dict(model=model, request=sha256(model.encode()).hexdigest(), route="-", status="unverified",
                     statement="-", reason="opaque", audit=dict(processes=0), replay=dict(processes=0))]
    result = dict(status="unverified", reason="opaque", scope=scope)
    return Call(15, dict(experimental=True, unsigned=True, profile=PROFILE, model=model, result=result), rows)


def wire(model: str, ignore: bool = False, cached: bool = False) -> Call:
    """Synthetic ordinary reports for exercising the collector without starting an engine."""
    call = empty_report()
    r = call.answer
    r.update(model=model, version=1, seconds=0.01)
    call.cached = cached
    expected, raw = 0, 150
    if model in ("admitted", "shifted_admitted"):
        r.update(outcome=dict(kind="ok"), generated=3, distinct=2, depth=2, distinct_by_depth=[1, 2])
        expected, raw = 1, 0
    elif model in ("masked_fault", "contradicted"):
        r["outcome"] = dict(kind="assumption", name="no")
        del r["distinct_by_depth"]
        expected, raw = 1, 10
    elif model == "earlier_violation":
        r.update(outcome=dict(kind="invariant", name="State::skip_one"), generated=2,
                 trace=[dict(action=None, args=[], state=dict(n=1))])
        expected, raw = 1, 12
    elif model in ("fault", "late_fault", "disabled_then_fault", "assumption_fault", "constraint_fault"):
        r["outcome"]["cause"] = "undefined"
        r["generated"] = {"late_fault": 2, "constraint_fault": 1}.get(model, 0)
        if model == "assumption_fault":
            del r["distinct_by_depth"]
        expected = 150
    elif model == "with_view":
        del r["outcome"]["cause"], r["distinct_by_depth"]
        r["expected"] = None
        expected = 150
    elif model == "with_property":
        r["unchecked"] = ["State::done"]
        expected = 150
    elif model in ("want_ok", "want_invariant"):
        r["expected"] = "ok" if model == "want_ok" else "invariant(State::small)"
        expected = 150
    elif model == "excluded":
        r["generated"] = 4
    call.code = raw if ignore else expected
    r.update(expectation_matched=expected == 0, passed=call.code == 0)
    return call


def with_grade(case: checks.Case, raw: Call) -> Call:
    graded = deepcopy(raw)
    empty = case.outcome == "empty_init"
    if empty:
        request = sha256(case.model.encode()).hexdigest()
        graded.attempts.append(dict(
            model=case.model, route="empty-init", status="graded", reason="-", request=request,
            statement="EmptyInitStatementV11.Claim", omitted=[["expect", case.position]],
            constraints=[] if case.constraint is None else [["constraints", case.constraint]], pending=[],
            replay=dict(processes=1), audit=dict(processes=1), proposal=dict(processes=0)))
    else:
        request = raw.answer["result"]["receipt"]["request"]
    graded.answer["test_grade"] = dict(
        statement="GradeStatementV11.Claim", request=request, slot=None,
        grade=dict(expected=dict(kind="empty_init", name=None), position=case.position, matched=empty,
                   actual=dict(kind="empty_init" if empty else "ok", name=None), setting=None, occurrence=None))
    return graded


def synthetic_call(case: checks.Case, flags: list[str], cache: Path, *, exhaust: bool = False) -> Call:
    model = case.model
    if "--json" in flags:
        return wire(model, "--ignore-expect" in flags, "4" in flags)
    if exhaust or "--experimental-allow-projection" not in flags:
        return refusal(model, dispatched=False)
    if model in ("admitted", "shifted_admitted"):
        raw = admitted(model, 2 if model == "admitted" else 3)
        return with_grade(case, raw) if checks.GRADE in flags else raw
    if model in ("empty", "shifted", "assumed", "filtered_zero", "constraint_empty") and checks.GRADE in flags:
        return with_grade(case, refusal(model, dispatched=False))
    constrained = model in ("late_fault", "constraint_fault", "earlier_violation")
    dispatched = constrained or model in ("fault", "disabled_then_fault", "masked_fault",
                                          "contradicted", "assumption_fault")
    return refusal(model, dispatched=dispatched, constrained=constrained)


class EmptyControls(unittest.TestCase):
    def test_grade_is_separate_from_the_initializer_stop_and_projected_success(self):
        for model in ("empty", "shifted", "assumed", "filtered_zero", "constraint_empty",
                      "admitted", "shifted_admitted"):
            case = CASES_BY_NAME[model]
            raw = synthetic_call(case, checks.FLAGS, Path())
            with self.subTest(model=model):
                check_pair(case, raw, with_grade(case, raw))
                with self.assertRaises(ValueError):
                    check_pair(case, raw, deepcopy(raw))

    def test_all_authored_parents_and_settings_are_checked(self):
        graph = surface()
        check_surface(graph)
        for i, item in enumerate(graph["files"][0]["ast"]["items"]):
            model = item["Model"]
            name = model["name"]["text"]
            for j, entry in enumerate(model["entries"]):
                changed = deepcopy(graph)
                del changed["files"][0]["ast"]["items"][i]["Model"]["entries"][j]
                with self.subTest(model=name, drop=entry["Set"]["key"]["text"]), self.assertRaises(ValueError):
                    check_surface(changed)
            changed = deepcopy(graph)
            # For with_fairness this moves the inherited expect from 2 to 3.
            parent = "shifted" if model["base"] == {"text": "empty"} else "empty"
            changed["files"][0]["ast"]["items"][i]["Model"]["base"] = {"text": parent}
            with self.subTest(model=name, parent=parent), self.assertRaises(ValueError):
                check_surface(changed)
            if len(model["entries"]) > 1:
                changed = deepcopy(graph)
                changed["files"][0]["ast"]["items"][i]["Model"]["entries"].reverse()
                with self.subTest(model=name, order="reversed in second dump"), self.assertRaises(ValueError):
                    check_surface(graph, changed)

    def test_new_precedence_cases_cannot_be_relabelled_as_empty(self):
        for model, alternatives in (
            ("masked_fault", ("empty", "fault")),
            ("disabled_then_fault", ("empty", "late_fault")),
            ("assumption_fault", ("empty", "contradicted", "fault")),
            ("constraint_fault", ("empty", "fault")),
            ("constraint_empty", ("constraint_fault", "excluded")),
            ("earlier_violation", ("empty", "late_fault")),
        ):
            with self.subTest(model=model):
                self.assertIn(model, CASES_BY_NAME)
                case = CASES_BY_NAME[model]
                for ignore in (False, True):
                    ordinary(case, wire(model, ignore), ignore)
                    for other in alternatives:
                        changed = wire(other, ignore)
                        changed.answer["model"] = model
                        with self.subTest(other=other, ignore=ignore), self.assertRaises(ValueError):
                            ordinary(case, changed, ignore)

    def test_earlier_violation_runs_both_certificate_calls(self):
        case = CASES_BY_NAME["earlier_violation"]
        with patch.object(checks, "invoke", side_effect=synthetic_call) as invoke:
            calls = checks.collect(case, Path("."))
        self.assertEqual(set(calls), {"ordinary", "ignored", "raw", "graded"})
        self.assertEqual([c.args[1] for c in invoke.call_args_list if "--json" not in c.args[1]],
                         [checks.FLAGS, [*checks.FLAGS, checks.GRADE]])
        for label in ("raw", "graded"):
            with self.subTest(label=label):
                changed = deepcopy(calls)
                changed[label].answer["test_grade"] = {"grade": {"matched": True}}
                with self.assertRaises(ValueError):
                    check_pair(case, changed["raw"], changed["graded"])

    def test_same_typed_error_and_match_different_generation(self):
        zero = empty_report()
        ordinary(CASES_BY_NAME["empty"], zero, False)
        excluded = empty_report(4)
        excluded.answer["model"] = "excluded"
        ordinary(CASES_BY_NAME["excluded"], excluded, False)
        for count in (4, False, 0.0, -1):
            with self.subTest(count=count), self.assertRaisesRegex(ValueError, "wrong ordinary evidence"):
                ordinary(CASES_BY_NAME["empty"], empty_report(count), False)

    def test_cached_raw_error_keeps_the_match_but_does_not_pass(self):
        raw = empty_report()
        raw.code, raw.cached, raw.answer["passed"] = 150, True, False
        ordinary(CASES_BY_NAME["empty"], raw, True, cached=True)
        raw.answer["expectation_matched"] = False
        with self.assertRaisesRegex(ValueError, "wrong expectation or exit"):
            ordinary(CASES_BY_NAME["empty"], raw, True, cached=True)

    def test_empty_search_has_no_frontier_or_grade(self):
        for field, value in (("distinct_by_depth", [1]), ("distinct_by_depth", [0]),
                             ("distinct_by_depth", None), ("test_grade", {"matched": True})):
            reply = empty_report()
            reply.answer[field] = value
            with self.subTest(field=field, value=value), self.assertRaises(ValueError):
                ordinary(CASES_BY_NAME["empty"], reply, False)

    def test_nonempty_mismatch_requires_exactly_one_admitted_start(self):
        case = CASES_BY_NAME["admitted"]
        reply = Call(1, dict(spec=ENTRY, model="admitted", expected="empty_init", passed=False,
                             expectation_matched=False, generated=3, distinct=2, depth=2,
                             distinct_by_depth=[1, 2], outcome=dict(kind="ok"), trace=[], unchecked=[]), [])
        ordinary(case, reply, False)
        reply.answer["distinct_by_depth"] = [2, 2]
        with self.assertRaisesRegex(ValueError, "admitted start"):
            ordinary(case, reply, False)

    def test_zero_counts_cannot_hide_a_fault_or_unchecked_property(self):
        fault = empty_report()
        fault.answer["outcome"]["cause"] = "undefined"
        with self.assertRaisesRegex(ValueError, "wrong error cause"):
            ordinary(CASES_BY_NAME["empty"], fault, False)
        unchecked = empty_report()
        unchecked.answer["unchecked"] = ["State::done"]
        with self.assertRaisesRegex(ValueError, "wrong ordinary evidence"):
            ordinary(CASES_BY_NAME["empty"], unchecked, False)

    def test_unchecked_property_prevents_an_ordinary_match(self):
        case = CASES_BY_NAME["with_property"]
        reply = empty_report()
        reply.answer.update(model=case.model, unchecked=["State::done"])
        with self.assertRaisesRegex(ValueError, "wrong expectation or exit"):
            ordinary(case, reply, False)
        reply.code = 150
        reply.answer.update(passed=False, expectation_matched=False)
        ordinary(case, reply, False)

    def test_no_grade_for_exclusions_siblings_or_another_expectation(self):
        for model in ("excluded", "with_property", "with_fairness", "with_view", "want_ok", "want_invariant"):
            case = CASES_BY_NAME[model]
            raw = refusal(model, dispatched=False)
            check_pair(case, raw, deepcopy(raw))
            # Keep model, raw result and inherited position intact. Even a
            # matching pair of initializer proof and comparison is out of scope.
            forged = with_grade(replace(case, outcome="empty_init"), raw)
            with self.subTest(model=model), self.assertRaises(ValueError):
                check_pair(case, raw, forged)
            for field in ("test_grade", "receipt", "attempts"):
                changed = deepcopy(raw)
                if field == "test_grade":
                    changed.answer[field] = None
                elif field == "receipt":
                    changed.answer["result"][field] = admitted().answer["result"]["receipt"]
                else:
                    changed.attempts = admitted().attempts
                with self.subTest(model=model, field=field), self.assertRaises(ValueError):
                    check_pair(case, raw, changed)

    def test_raw_refusal_needs_its_own_initializer_audit(self):
        for model in ("empty", "shifted", "filtered_zero"):
            case = CASES_BY_NAME[model]
            raw = refusal(model, dispatched=False)
            for key, value in (
                ("request", "b" * 64), ("model", "other"), ("route", "whole"),
                ("statement", checks.CLAIM), ("status", "verified-projected"), ("pending", [{}]),
                ("omitted", [["expect", 5 - case.position]]), ("constraints", [["constraints", 0]]),
                ("replay", {"processes": 0}), ("audit", {"processes": True}),
            ):
                changed = with_grade(case, raw)
                changed.attempts[0][key] = value
                with self.subTest(model=model, key=key), self.assertRaises(ValueError):
                    check_pair(case, raw, changed)
            for key, value in (("position", 5 - case.position), ("matched", 1), ("setting", "expect"),
                               ("occurrence", {}), ("actual", {"kind": "ok", "name": None})):
                changed = with_grade(case, raw)
                changed.answer["test_grade"]["grade"][key] = value
                with self.subTest(model=model, key=key), self.assertRaises(ValueError):
                    check_pair(case, raw, changed)
            tampered = with_grade(case, raw)
            tampered.answer["result"]["receipt"] = admitted().answer["result"]["receipt"]
            with self.assertRaises(ValueError):
                check_pair(case, raw, tampered)

    def test_faults_and_false_assumptions_keep_only_their_own_refusal(self):
        for model in ("fault", "late_fault", "contradicted", "masked_fault", "disabled_then_fault",
                      "assumption_fault", "constraint_fault", "earlier_violation"):
            case = CASES_BY_NAME[model]
            constrained = model in ("late_fault", "constraint_fault", "earlier_violation")
            raw = refusal(model, dispatched=True, constrained=constrained)
            check_pair(case, raw, deepcopy(raw))
            for wrong in (refusal(model, dispatched=False),
                          refusal(model, dispatched=True, constrained=not constrained)):
                with self.subTest(model=model, scope=wrong.answer["result"]["scope"]), self.assertRaises(ValueError):
                    check_pair(case, wrong, deepcopy(wrong))
            for key, value in (("model", "empty"), ("request", "0" * 64), ("route", ""),
                               ("statement", "SourceStatementV11.Claim"), ("status", "verified-projected")):
                changed = deepcopy(raw)
                changed.attempts[0][key] = value
                with self.subTest(model=model, key=key), self.assertRaises(ValueError):
                    check_pair(case, changed, deepcopy(changed))
            graded = deepcopy(raw)
            graded.answer["test_grade"] = {"grade": {"matched": True}}
            with self.subTest(model=model), self.assertRaises(ValueError):
                check_pair(case, raw, graded)

    def test_agreeing_copies_cannot_shift_the_inherited_position(self):
        case = CASES_BY_NAME["admitted"]
        raw = admitted()
        check_pair(case, raw, with_grade(case, raw))
        # Change the shared setting in the result, omission explanation and both audits.
        raw.answer["result"]["scope"]["omitted"][0][1] = 3
        with self.assertRaisesRegex(ValueError, "wrong projected proof or position"):
            check_pair(case, raw, deepcopy(raw))
        raw.answer["model"] = "shifted_admitted"
        for attempt in raw.attempts:
            attempt["model"] = "shifted_admitted"
        shifted = CASES_BY_NAME["shifted_admitted"]
        check_pair(shifted, raw, with_grade(shifted, raw))

    def test_both_calls_need_a_fresh_final_audit(self):
        case = CASES_BY_NAME["admitted"]
        for key, value in (("request", "b" * 64), ("model", "shifted_admitted"),
                           ("statement", "GradeStatementV11.Claim"), ("status", "unverified"),
                           ("omitted", [["expect", 3]]), ("audit", {"processes": 0}),
                           ("audit", {"processes": True}), ("replay", {"processes": -1})):
            for index in (0, 1):
                calls = [admitted(), with_grade(case, admitted())]
                calls[index].attempts[-1][key] = value
                with self.subTest(key=key, value=value, call=index), self.assertRaises(ValueError):
                    check_pair(case, *calls)

    def test_prior_proof_cannot_replace_a_missing_or_reordered_final_audit(self):
        case = CASES_BY_NAME["admitted"]
        for order in ([], [0], [1, 0], [0, 1, 1]):
            changed = with_grade(case, admitted())
            changed.attempts = [changed.attempts[i] for i in order]
            with self.subTest(order=order), self.assertRaisesRegex(ValueError, "missing or reordered"):
                check_pair(case, admitted(), changed)

    def test_optimized_python_stops_before_collection(self):
        for script in ("check_empty.py", "test_empty.py"):
            for flags in (["-O"], ["-OO"], []):
                env = dict(os.environ)
                if not flags:
                    env["PYTHONOPTIMIZE"] = "2"
                path = Path(__file__).with_name(script)
                proc = subprocess.run([sys.executable, "-B", *flags, str(path)], env=env,
                                      text=True, capture_output=True)
                with self.subTest(script=script, flags=flags):
                    self.assertEqual((proc.returncode, proc.stdout, proc.stderr),
                                     (1, "", "corpus checks require assertions\n"))


class PacketControls(unittest.TestCase):
    revision = "d" * 40
    tools = {name: sha256(name.encode()).hexdigest() for name in (checks.BIN, *checks.DUMPS, "lean")}

    @classmethod
    def setUpClass(cls):
        # Exercise the real exporter with synthetic process replies. No tools or retained runs are needed.
        output = StringIO()
        dump = subprocess.CompletedProcess([], 0, json.dumps(surface()))
        with (patch.object(checks, "invoke", synthetic_call),
              patch.object(checks, "tool_digests", return_value=cls.tools),
              patch.object(subprocess, "run", return_value=dump),
              redirect_stdout(output), redirect_stderr(StringIO())):
            checks.main(cls.revision)
        cls.text = output.getvalue()

    def test_validate_saved_export_without_tools(self):
        checksum = sha256(self.text.encode()).hexdigest()
        with patch.object(subprocess, "run", side_effect=AssertionError("offline check invoked a tool")):
            packet = checks.validate_packet(self.text, self.revision, self.tools)
            self.assertEqual(set(packet["cases"]), set(CASES_BY_NAME))
            with self.assertRaisesRegex(ValueError, "missing independent"):
                checks.validate_packet(self.text, self.revision)
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "baseline.json"
            path.write_bytes(self.text.encode())
            command = [sys.executable, "-B", checks.__file__, "--validate", self.revision, str(path), checksum]
            saved = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual(saved.returncode, 0, saved.stderr)
            self.assertIn(packet["run"], saved.stdout)
            path.write_bytes(self.text.rstrip().encode())
            tampered = subprocess.run(command, capture_output=True, text=True)
            self.assertEqual((tampered.returncode, tampered.stdout), (1, ""))
            self.assertIn("changed baseline bytes", tampered.stderr)

    def test_reject_changed_metadata_and_malformed_json(self):
        for field, value in (("revision", "c" * 40), ("run", "stale"), ("sha256", "a" * 64),
                             ("entry", "other.spock"), ("tools", dict(self.tools, lean="b" * 64)),
                             ("flags", []), ("grade_flag", None), ("extra", True)):
            packet = json.loads(self.text)
            packet[field] = value
            with self.subTest(field=field), self.assertRaises(ValueError):
                checks.validate_packet(json.dumps(packet), self.revision, self.tools)
        for text in (self.text[:-2], '{"revision":"stale",' + self.text[1:], self.text.replace("0.01", "NaN")):
            with self.assertRaises(ValueError):
                checks.validate_packet(text, self.revision, self.tools)

    def test_offline_rechecks_all_routes_even_with_a_fresh_checksum(self):
        for path, value in (
            ("empty.ordinary.answer.distinct_by_depth", [1]),
            ("empty.ordinary.answer.receipt", admitted().answer["result"]["receipt"]),
            ("empty.ordinary.attempts", {}),
            ("empty.raw.code", 0),
            ("empty.exhausted.answer.test_grade", {"matched": True}),
            ("empty.no_consent.code", 0),
            ("excluded.ordinary.answer.test_grade", {"matched": True}),
            ("excluded.warm_ignored.cached", False),
            ("constraint_fault.ordinary.answer.generated", 0),
            ("constraint_empty.graded.answer.result.scope", {}),
            ("earlier_violation.graded.answer.test_grade", None),
            ("earlier_violation.raw.attempts", []),
            ("admitted.raw_second.attempts", []),
            ("shifted_admitted.graded_first.answer.result.scope.omitted", [["expect", 2]]),
        ):
            packet = json.loads(self.text)
            node = packet["cases"]
            *keys, last = path.split(".")
            for key in keys:
                node = node[key]
            node[last] = value
            text = json.dumps(packet)
            with self.subTest(path=path), self.assertRaises(ValueError):
                checks.validate_packet(text, self.revision, checksum=sha256(text.encode()).hexdigest())

    def test_missing_calls_or_reused_requests_fail(self):
        for path in (("masked_fault",), ("earlier_violation", "graded"), ("empty", "cold_ignored"),
                     ("admitted", "raw_second"), ("empty", "raw", "cached")):
            packet = json.loads(self.text)
            node = packet["cases"]
            for key in path[:-1]:
                node = node[key]
            del node[path[-1]]
            with self.subTest(path=path), self.assertRaises(ValueError):
                checks.validate_packet(json.dumps(packet), self.revision, self.tools)
        packet = json.loads(self.text)
        cases = packet["cases"]
        for label in ("raw", "graded"):
            cases["fault"][label]["attempts"][0]["request"] = cases["late_fault"][label]["attempts"][0]["request"]
        with self.assertRaisesRegex(ValueError, "reused request"):
            checks.validate_packet(json.dumps(packet), self.revision, self.tools)


if __name__ == "__main__":
    unittest.main()
