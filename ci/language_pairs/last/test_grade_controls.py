"""Exercise the live pair exporter with synthetic responses at the CLI boundary."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import grade_controls
import grades
from cases import BIN, DUMPS
from test_grades import BOUNDED, DEADLOCK, OK, SMALL, UNIT, certificate, label, proof, report

TOOLS = {tool: sha256(tool.encode()).hexdigest() for tool in (BIN, *DUMPS, "lean")}


def request(model):
    return sha256(model.encode()).hexdigest()


class GradeCapture:
    def setUp(self):
        self.outputs = {}
        self.logs = {}
        self.history = {}
        self.sequences = {}
        self.calls = []
        self.dumps = []
        self.extra_files = []
        self.duplicate = None
        self.diagnostics = {}
        for stem, expected, bug, duty, failure in [
            ("success", OK, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            ("live", DEADLOCK, DEADLOCK, None, "deadlock"),
            ("invariant", SMALL, SMALL, "invariants", {"predicateFalse": {"slot": 0}}),
            ("step", UNIT, UNIT, "step_properties", {"stepPropertyFalse": {"slot": 0}}),
            ("property", BOUNDED, BOUNDED, "properties", {"propertyFalse": {"position": 2, "index": 0}}),
        ]:
            for suffix, code, actual in [("ok", 0, OK), ("bad", 1, bug)]:
                model = f"{stem}_{suffix}"
                matched = expected == actual
                source = grades.DEADLOCK if stem == "live" else grades.EXPECT
                ordinary_exit, ordinary = report(actual, matched)
                action = "State::stop" if stem == "live" else "State::jump"
                trace = [dict(action=None, args=[], state=dict(n=0)),
                         dict(action=action, args=[], state=dict(n=2))] if code else []
                ordinary.update(model=model, spec=str(source), trace=trace, expected=label(expected),
                                expectation_matched=matched, passed=matched, seconds=0.0125,
                                version=1, generated=3, distinct=2, depth=2)
                raw = dict(certificate(deepcopy(failure) if code else None), model=model,
                           profile=["experimental-ghost-carriers", "experimental-generic-functions",
                                    "experimental-struct-lets"])
                result = raw["result"]
                result.update(engine="finite", semantics="v1.1")
                if stem in ("live", "success"):
                    result["omissions"] = [dict(setting=["expect", 3], reason={"test-expectation": label(expected)})]
                if stem == "step":
                    result["step_properties"] = dict(position=2, names=["unit"])
                if stem == "property":
                    prop = dict(position=2, index=0, standing="selected", open=False)
                    result["temporal"] = dict(request=request(model), properties=[prop])
                    if code:
                        ordinary["back_to"] = 1
                        result["temporal"]["lasso"] = dict(states=[dict(n=0), dict(n=2)], back=None)
                statement = {"step": "Step", "property": "Temporal"}.get(stem, "Source") + "StatementV11.Claim"
                raw["result"]["receipt"] = dict(request=request(model), statement=statement)
                grade = deepcopy(proof(expected, actual, matched, duty if code else None))
                grade["request"] = request(model)
                answer = dict(deepcopy(raw), test_grade=grade)
                self.outputs[model] = {("--json", "--no-cache"): (ordinary_exit, ordinary),
                                       tuple(grades.FLAGS): (code, raw),
                                       (*grades.FLAGS, grades.GRADE): (code, answer)}
                route = {"step": "edge", "property": "lasso"}.get(stem, "spans") if code else "whole"
                self.logs[model] = dict(model=model, request=request(model), route=route, statement=statement,
                                        reason="-" if code else "projected: expect@3",
                                        status=raw["result"]["status"], audit=dict(processes=1),
                                        replay=dict(processes=1))
                if not code:
                    self.logs[model]["omitted"] = [["expect", 3]]

    def cli(self, command, *, capture_output, text, env=None):
        binary, *rest = command
        if binary in DUMPS:
            entry, = rest
            self.dumps.append((binary, entry))
            graph = dict(entry=entry, files=[dict(path=entry), *self.extra_files],
                         lowered=dict.fromkeys(self.outputs))
            return subprocess.CompletedProcess(command, 0, json.dumps(graph), "")
        self.assertEqual(binary, BIN)
        verb, source, flag, model, *flags = rest
        self.assertEqual((verb, flag), ("check", "--model"))
        args = tuple(flags)
        self.calls.append((model, args))
        self.assertEqual(Path(source), grades.DEADLOCK if model.startswith("live_") else grades.EXPECT)
        self.assertIn(f"model {model} ", Path(source).read_text())
        if args != ("--json", "--no-cache") and model in self.logs:
            with Path(env["SPOCK_SOURCE_COSTS"]).open("a") as log:
                call = "raw" if args == tuple(grades.FLAGS) else "graded"
                attempts = self.sequences.get((model, call), [*self.history.get(model, []), self.logs[model]])
                for attempt in attempts:
                    print(json.dumps(attempt), file=log)
        code, reply = self.outputs[model][args]
        payload = json.dumps(reply) if reply is not None else ""
        if self.duplicate == (model, args):
            payload = '{"model":"other",' + payload[1:]
        return subprocess.CompletedProcess(command, code, payload, self.diagnostics.get((model, args), ""))

    def ordinary(self, model):
        return self.outputs[model][("--json", "--no-cache")][1]

    def answer(self, model):
        return self.outputs[model][(*grades.FLAGS, grades.GRADE)][1]

    def raw(self, model):
        return self.outputs[model][tuple(grades.FLAGS)][1]

    def export(self, stdout):
        self.stderr = StringIO()
        with (patch.object(subprocess, "run", self.cli),
              patch.object(grade_controls, "tool_digests", return_value=TOOLS),
              redirect_stdout(stdout), redirect_stderr(self.stderr)):
            grade_controls.main("a" * 40)

    def competing(self):
        whole = dict(self.logs["property_ok"], reason="projected: expect@3", wall_s=1)
        proposal = dict(whole, route="proposed", statement="SourceStatementV11.Claim",
                        omitted=[["properties", 2], ["expect", 3]], reason="projected: properties@2 ...",
                        replay=dict(processes=4))
        raw = self.sequences["property_ok", "raw"] = [whole, proposal]
        graded = self.sequences["property_ok", "graded"] = deepcopy(raw)
        graded[0]["wall_s"] = 2
        return raw, graded

    def confirmation(self, model="success_ok"):
        for response in (self.raw(model), self.answer(model)):
            response["result"]["engine"] = "finite"
        whole = dict(self.logs[model], wall_s=1, reason="projected: expect@3")
        proposal = dict(deepcopy(whole), route="proposed", replay=dict(processes=4))
        raw = self.sequences[model, "raw"] = [proposal, whole]
        graded = self.sequences[model, "graded"] = deepcopy(raw)
        graded[1]["wall_s"] = 2
        return raw, graded


class GradePairs(GradeCapture, unittest.TestCase):
    def rejected(self, *diagnostics):
        stdout = StringIO()
        with self.assertRaises(ValueError) as error:
            self.export(stdout)
        self.assertEqual(stdout.getvalue(), "")
        message = str(error.exception)
        if diagnostics:
            self.assertIn(message, self.stderr.getvalue())
            for diagnostic in diagnostics:
                self.assertIn(diagnostic, message)
        return message

    def test_complete_artifact_keeps_raw_exits_and_mismatches(self):
        stdout = StringIO()
        self.export(stdout)
        self.assertEqual(self.calls, [(model, args) for model in self.outputs for args in self.outputs[model]])
        data = json.loads(stdout.getvalue())
        self.assertEqual(data["revision"], "a" * 40)
        self.assertEqual(data["tools"], TOOLS)
        self.assertRegex(data["run"], r"^[0-9a-f]{32}$")
        self.assertIn("grade-pairs run " + data["run"], self.stderr.getvalue())
        self.assertCountEqual(self.dumps, [(tool, str(path)) for tool in DUMPS
                                          for path in (grades.EXPECT, grades.DEADLOCK)])
        self.assertEqual(set(data["pairs"]), {"success", "live", "invariant", "step", "property"})
        for stem, pair in data["pairs"].items():
            source = grades.DEADLOCK if stem == "live" else grades.EXPECT
            self.assertEqual(pair["source"], str(source))
            self.assertEqual(pair["sha256"], sha256(source.read_bytes()).hexdigest())
            self.assertEqual(pair["files"], {str(source): pair["sha256"]})
            for suffix, code in [("ok", 0), ("bad", 1)]:
                model = f"{stem}_{suffix}"
                side = pair[suffix]
                self.assertEqual(side["ordinary"], dict(self.ordinary(model), seconds="0.0125"))
                self.assertEqual(side["raw"], self.raw(model))
                self.assertEqual(side["graded"], self.answer(model))
                self.assertEqual(side["graded_exit"], code)
                self.assertEqual(side["raw_attempt"], self.logs[model])
                self.assertEqual(side["raw_attempts"], [self.logs[model]])
                self.assertEqual(side["graded_attempts"], [self.logs[model]])
                self.assertEqual(side["test_grade"], self.answer(model)["test_grade"])
                self.assertEqual(side["attempt"], self.logs[model])
                self.assertEqual(side["raw_exit"], code)
                matched = (stem == "success") == (suffix == "ok")
                self.assertIs(side["test_grade"]["grade"]["matched"], matched)
                self.assertEqual(side["ordinary_exit"], int(not matched))

    def test_each_export_has_a_new_run_even_with_identical_replies(self):
        first, second = StringIO(), StringIO()
        self.export(first)
        self.export(second)
        a, b = json.loads(first.getvalue()), json.loads(second.getvalue())
        self.assertNotEqual(a.pop("run"), b.pop("run"))
        self.assertEqual(a, b)

    def test_rejects_wrong_ordinary_model_despite_matching_outcome_and_exit(self):
        self.ordinary("success_ok")["model"] = "invariant_ok"
        self.rejected()

    def test_linker_warning_keeps_the_raw_answer_and_stays_off_packet_stdout(self):
        flags = tuple(grades.FLAGS)
        warning = "ld64.lld: warning: directory not found for option -L/usr/local/lib\n"
        self.diagnostics["success_ok", flags] = warning * 4
        stdout = StringIO()
        self.export(stdout)
        self.assertIn(warning.strip(), self.stderr.getvalue())
        self.assertNotIn("ld64.lld", stdout.getvalue())
        side = json.loads(stdout.getvalue())["pairs"]["success"]["ok"]
        self.assertEqual(side["raw"], self.raw("success_ok"))
        self.assertEqual(side["raw_exit"], 0)
        for code, response in ((1, self.raw("success_ok")), (0, None)):
            with self.subTest(code=code):
                self.outputs["success_ok"][flags] = (code, response)
                self.rejected()

    def test_duplicate_cli_response_keys_do_not_disappear_before_validation(self):
        for flags in self.outputs["step_bad"]:
            with self.subTest(flags=flags):
                self.duplicate = ("step_bad", flags)
                self.assertIn("duplicate", self.rejected())

    def test_unexpected_import_never_reaches_the_checker(self):
        self.extra_files.append(dict(path="other.spock"))
        self.rejected()
        self.assertEqual(self.calls, [])

    def test_live_measurements_preserve_decimal_values_outside_integer_evidence(self):
        row = self.logs["live_bad"]
        row.update(wall_s=1.5, proposal=dict(processes=0, cpu_s=0.0, peak_mb=0.0))
        row["audit"].update(cpu_s=0.07, peak_mb=2)
        stdout = StringIO()
        self.export(stdout)
        side = json.loads(stdout.getvalue())["pairs"]["live"]["bad"]
        self.assertEqual(side["attempt"]["wall_s"], "1.5")
        self.assertEqual(side["attempt"]["proposal"], dict(processes=0, cpu_s="0.0", peak_mb="0.0"))
        self.assertEqual(side["attempt"]["audit"], dict(processes=1, cpu_s="0.07", peak_mb=2))

    def test_exports_graded_finite_confirmation_using_structured_omissions(self):
        raw, graded = self.confirmation()
        graded[0]["reason"] = "truncated"
        stdout = StringIO()
        self.export(stdout)
        side = json.loads(stdout.getvalue())["pairs"]["success"]["ok"]
        self.assertEqual(side["attempt"], graded[1])
        self.assertNotEqual(side["attempt"], raw[1])
        self.assertTrue(side["test_grade"]["grade"]["matched"])

    def test_step_confirmation_exports_graded_whole_and_keeps_mismatch(self):
        raw, graded = self.confirmation("step_ok")
        stdout = StringIO()
        self.export(stdout)
        side = json.loads(stdout.getvalue())["pairs"]["step"]["ok"]
        self.assertEqual(side["attempt"], graded[1])
        self.assertNotEqual(side["attempt"], raw[1])
        self.assertEqual(side["attempt"]["statement"], "StepStatementV11.Claim")
        self.assertFalse(side["test_grade"]["grade"]["matched"])

    def test_step_confirmation_requires_identical_typed_omissions(self):
        for call in (0, 1):
            for index in (0, 1):
                for position in (2, 3.0):
                    with self.subTest(call=call, index=index, position=position):
                        self.confirmation("step_ok")[call][index]["omitted"] = [["expect", position]]
                        self.rejected("omitted must match receipt scope")

    def test_confirmation_requires_finite_engine(self):
        for engine in (None, "induction"):
            with self.subTest(engine=engine):
                self.confirmation()
                for response in (self.raw("success_ok"), self.answer("success_ok")):
                    response["result"]["engine"] = engine
                self.rejected()

    def reject_substituted_confirmation(self, model, statement):
        for rows in self.confirmation(model):
            for row in rows:
                row["statement"] = statement
        for response in (self.raw(model), self.answer(model)):
            response["result"]["receipt"]["statement"] = statement
        self.rejected()

    def test_source_duty_rejects_consistent_step_substitution(self):
        self.reject_substituted_confirmation("success_ok", "StepStatementV11.Claim")

    def test_step_duty_rejects_consistent_source_substitution(self):
        self.reject_substituted_confirmation("step_ok", "SourceStatementV11.Claim")

    def test_confirmation_checks_both_audits_on_each_call(self):
        for side in (0, 1):
            for index in (0, 1):
                for field, value in [
                    ("omitted", [["expect", 3.0]]), ("omitted", [["expect", 2]]), ("omitted", []),
                    ("omitted", [["expect", 3], ["expect", 3]]), ("omitted", None),
                    ("model", "invariant_ok"), ("request", request("success_bad")),
                    ("statement", "TemporalStatementV11.Claim"), ("status", "refuted"),
                    *((stage, dict(processes=count)) for stage in ("audit", "replay")
                      for count in (0, False, True, 1.0)),
                ]:
                    with self.subTest(side=side, index=index, field=field, value=value):
                        self.confirmation()[side][index][field] = value
                        self.rejected()

    def test_identical_invalid_confirmations_still_fail(self):
        for change in ("swapped", "duplicate", "wrong scope", "timeout"):
            with self.subTest(change=change):
                for rows in self.confirmation():
                    if change == "swapped":
                        rows.reverse()
                    elif change == "duplicate":
                        rows[0] = rows[1]
                    elif change == "wrong scope":
                        for row in rows:
                            row["omitted"] = [["invariants", 2]]
                    else:
                        rows.append(dict(rows[1], status="unverified", reason="timeout"))
                self.rejected()

    def test_confirmation_cannot_disappear_from_one_call(self):
        for side in (0, 1):
            with self.subTest(side=side):
                self.confirmation()[side].pop(0)
                self.assertIn("grade changed the attempt sequence", self.rejected())

    def test_three_attempts_are_never_accepted_even_with_only_one_verdict(self):
        final = self.logs["success_ok"]
        self.history["success_ok"] = [dict(final, status="unverified", statement="-")] * 2
        self.rejected("too many attempts")

    def test_exports_the_graded_whole_audit_even_when_proposal_ran_last(self):
        raw, graded = self.competing()
        graded[1]["reason"] = "truncated"
        stdout = StringIO()
        self.export(stdout)
        pairs = json.loads(stdout.getvalue())["pairs"]
        self.assertEqual(pairs["property"]["ok"]["raw_attempts"], raw)
        self.assertEqual(pairs["property"]["ok"]["graded_attempts"], graded)
        self.assertEqual(pairs["property"]["ok"]["raw_attempt"], raw[0])
        self.assertEqual(pairs["property"]["ok"]["attempt"], graded[0])
        self.assertNotEqual(graded[0], raw[0])
        self.assertFalse(pairs["property"]["ok"]["test_grade"]["grade"]["matched"])
        self.assertEqual(pairs["property"]["bad"]["raw_exit"], 1)

    def test_call_boundary_cannot_be_inferred_from_concatenated_rows(self):
        for split in (0, 1, 3, 4):
            with self.subTest(split=split):
                raw, graded = self.competing()
                rows = raw + graded
                raw[:], graded[:] = rows[:split], rows[split:]
                self.rejected()

    def test_rejects_corrupt_sequence_in_either_call(self):
        for side in (0, 1):
            for change in ("swapped", "missing whole", "missing proposal", "duplicate", "timeout"):
                with self.subTest(side=side, change=change):
                    rows = self.competing()[side]
                    if change == "swapped":
                        rows.reverse()
                    elif change == "missing whole":
                        rows.pop(0)
                    elif change == "missing proposal":
                        rows.pop()
                    elif change == "duplicate":
                        rows.append(rows[1])
                    else:
                        rows.append(dict(rows[1], status="unverified", statement="-", reason="timeout"))
                    self.rejected()

    def test_rejects_unbound_or_unaudited_competitors_in_either_call(self):
        for side in (0, 1):
            for index in (0, 1):
                for field, value in [
                    ("request", request("property_bad")), ("model", "step_ok"), ("route", "-"),
                    ("statement", "StepStatementV11.Claim"), ("status", "refuted"),
                    ("status", "verified-full"), ("status", "unverified"),
                    ("omitted", [["properties", 1]]), ("omitted", []),
                    *((stage, dict(processes=count)) for stage in ("audit", "replay")
                      for count in (0, False, True, 1.0)),
                ]:
                    with self.subTest(side=side, index=index, field=field, value=value):
                        self.competing()[side][index][field] = value
                        self.rejected()

    def test_matching_calls_cannot_hide_invalid_projections(self):
        for index, invalid in [
            (0, [[["expect", 3.0]], [["expect", 2]], [["expect", 3], ["properties", 2]]]),
            (1, [[], [["expect", 3]], [["properties", 3]], [["properties", 2.0]],
                 [["properties", True]], [["properties", 2], ["unknown", 3]],
                 [["properties", 2], ["properties", 2]], [["properties", 2], ["expect", 3.0]],
                 ["properties", 2], {"properties": 2}]),
        ]:
            for omitted in [None, *invalid]:
                with self.subTest(index=index, omitted=omitted):
                    for rows in self.competing():
                        if omitted is None:
                            del rows[index]["omitted"]
                        else:
                            rows[index]["omitted"] = omitted
                    self.rejected()

    def test_receipt_must_select_the_whole_temporal_projection(self):
        self.competing()
        for response in (self.raw("property_ok"), self.answer("property_ok")):
            response["result"]["receipt"]["statement"] = "SourceStatementV11.Claim"
        self.rejected()

    def test_matching_projections_cannot_hide_extra_scope(self):
        self.competing()
        for response in (self.raw("property_ok"), self.answer("property_ok")):
            response["result"]["scope"]["pending"] = [["properties", 2]]
        self.rejected()

    def test_individually_valid_projections_must_agree_across_calls(self):
        raw, _ = self.competing()
        raw[1]["omitted"] = [["properties", 2]]
        self.assertIn("grade changed the attempt sequence", self.rejected())

    def test_ordinary_audit_is_required_in_each_call(self):
        model = "property_bad"
        final = self.logs[model]
        for call in ("raw", "graded"):
            for rows in ([], [dict(final, audit=dict(processes=False))], [final, final],
                         [dict(final, status="verified-projected"), final]):
                with self.subTest(call=call, rows=rows):
                    self.sequences = {(model, call): rows}
                    self.rejected()

    def test_swapped_requests_even_when_both_responses_agree(self):
        for model, other in [("live_ok", "live_bad"), ("live_bad", "live_ok")]:
            self.raw(model)["result"]["receipt"]["request"] = request(other)
            self.answer(model)["result"]["receipt"]["request"] = request(other)
            self.answer(model)["test_grade"]["request"] = request(other)
        self.rejected()

    def test_duplicate_request_even_in_attempt_log(self):
        model = "invariant_bad"
        duplicate = request("success_bad")
        self.raw(model)["result"]["receipt"]["request"] = duplicate
        self.answer(model)["result"]["receipt"]["request"] = duplicate
        self.answer(model)["test_grade"]["request"] = duplicate
        self.logs[model]["request"] = duplicate
        self.rejected()

    def test_missing_last_grade_never_publishes_a_prefix(self):
        del self.answer("property_bad")["test_grade"]
        self.rejected()

    def test_missing_attempts_for_last_side(self):
        del self.logs["property_bad"]
        self.rejected()

    def test_wrong_side_even_with_correct_outcome(self):
        for response in [self.raw("step_ok"), self.answer("step_ok")]:
            response["model"] = "property_ok"
        self.rejected()

    def test_consistently_shifted_predicate_slot(self):
        for response in [self.raw("success_bad"), self.answer("success_bad")]:
            response["result"]["failure"]["predicateFalse"]["slot"] = 1
        grade = self.answer("success_bad")["test_grade"]
        grade["slot"] = grade["grade"]["occurrence"]["index"] = 1
        self.rejected()

    def test_consistently_shifted_property_position(self):
        for response in [self.raw("property_bad"), self.answer("property_bad")]:
            response["result"]["failure"]["propertyFalse"]["position"] = 1
        self.answer("property_bad")["test_grade"]["grade"]["occurrence"]["position"] = 1
        self.rejected()

    def test_failed_property_reports_exact_raw_json_only_on_stderr(self):
        for response in (self.raw("property_bad"), self.answer("property_bad")):
            response["result"]["states"] = 3
        message = self.rejected()
        marker = "property_bad raw result "
        line, = (line for line in self.stderr.getvalue().splitlines() if line.startswith(marker))
        self.assertEqual(json.loads(line.removeprefix(marker)), self.raw("property_bad")["result"])
        self.assertIn("$.states expected 2, got 3", message)

    def test_shifted_expectation_and_omission(self):
        for position in [4, True, 3.0]:
            with self.subTest(position=position):
                for response in [self.raw("live_ok"), self.answer("live_ok")]:
                    response["result"]["scope"]["omitted"][0][1] = position
                self.answer("live_ok")["test_grade"]["grade"]["position"] = position
                self.rejected()

    def test_boolean_slot_and_noninteger_position(self):
        grade = self.answer("step_bad")["test_grade"]
        grade["slot"] = False
        self.rejected()
        grade["slot"] = 0
        grade["grade"]["occurrence"]["position"] = 2.0
        self.rejected()

    def test_wrong_duty(self):
        self.answer("invariant_bad")["test_grade"]["grade"]["setting"] = "inductive"
        self.rejected()

    def test_changed_raw_result_or_exit(self):
        self.raw("live_bad")["result"]["states"] = 3
        self.rejected()
        self.raw("live_bad")["result"]["states"] = 2
        self.outputs["live_bad"][tuple(grades.FLAGS)] = (0, self.raw("live_bad"))
        self.rejected()

    def test_mismatch_cannot_be_reported_as_a_match(self):
        self.answer("property_ok")["test_grade"]["grade"]["matched"] = True
        self.rejected()

    def single_verdict(self, model, retry):
        final = self.logs[model]
        prior = []
        if retry:
            prior.append(dict(model=model, request=request(model), route="proposed", status="unverified",
                              reason="resource timeout", statement="-", audit=dict(processes=0), replay=dict(processes=0)))
        raw = self.sequences[model, "raw"] = [*prior, deepcopy(final)]
        graded = self.sequences[model, "graded"] = deepcopy(raw)
        graded[-1]["audit"]["processes"] = 2
        return raw[-1], graded[-1]

    def test_matching_single_verdicts_cannot_hide_wrong_omissions(self):
        for model in ("property_ok", "step_ok"):
            for retry in (False, True):
                for omitted in (None, [["properties", 2]], [["expect", 3.0]], [["expect", 3], ["expect", 3]]):
                    with self.subTest(model=model, retry=retry, omitted=omitted):
                        self.sequences = {}
                        for row in self.single_verdict(model, retry):
                            if omitted is None:
                                del row["omitted"]
                            else:
                                row["omitted"] = omitted
                        self.rejected("omitted must match receipt scope")

    def test_retry_keeps_the_valid_final_attempt(self):
        raw, final = self.single_verdict("property_ok", retry=True)
        stdout = StringIO()
        self.export(stdout)
        self.assertEqual(json.loads(stdout.getvalue())["pairs"]["property"]["ok"]["attempt"], final)
        self.assertNotEqual(raw, final)
        self.assertNotIn("final audit failed", self.stderr.getvalue())

    def test_wrong_final_statement(self):
        self.logs["property_ok"]["statement"] = "SourceStatementV11.Claim"
        self.rejected("property_ok final audit failed",
                      "statement expected 'TemporalStatementV11.Claim', got 'SourceStatementV11.Claim'")

    def test_wrong_final_status(self):
        self.logs["property_bad"]["status"] = "verified-projected"
        self.rejected("status expected 'refuted', got 'verified-projected'")

    def test_missing_statement_and_boolean_status(self):
        final = self.logs["property_ok"]
        del final["statement"]
        final["status"] = False
        self.rejected("statement expected 'TemporalStatementV11.Claim', got <missing>",
                      "status expected 'verified-projected', got False (bool vs str)")

    def test_success_before_timeout_cannot_supply_the_final_audit(self):
        final = self.logs["property_ok"]
        self.history["property_ok"] = [dict(final, route="whole", reason="-")]
        final.update(route="proposed", status="unverified", reason="resource timeout", statement="-",
                     replay=dict(processes=0), audit=dict(processes=False))
        message = self.rejected("statement expected 'TemporalStatementV11.Claim', got '-'",
                                "status expected 'verified-projected', got 'unverified'",
                                "replay.processes expected positive int, got 0 (int)",
                                "audit.processes expected positive int, got False (bool)",
                                "attempts 1..2 of 2", "#1 route='whole' status='verified-projected'",
                                "#2 route='proposed' status='unverified'",
                                "reason='resource timeout' replay=0 audit=False")
        self.assertLess(message.index("#1 "), message.index("#2 "))

    def test_process_counts_reject_boolean_zero_and_nonintegers(self):
        for stage in ("replay", "audit"):
            for count in (False, True, 0, -1, 1.0):
                with self.subTest(stage=stage, count=count):
                    self.logs["property_ok"][stage]["processes"] = count
                    self.rejected(f"{stage}.processes expected positive int, got {count} ({type(count).__name__})")
            self.logs["property_ok"][stage]["processes"] = 1

    def test_missing_process_counts(self):
        final = self.logs["property_bad"]
        del final["audit"]
        final["replay"] = {}
        self.rejected("audit.processes expected positive int, got <missing>",
                      "replay.processes expected positive int, got <missing>")

    def test_diagnostic_limits_history_and_escapes_long_fields(self):
        final = self.logs["property_ok"]
        self.history["property_ok"] = [dict(final, reason=f"retry-{i}") for i in range(1, 101)]
        final.update(status="unverified", reason="timeout\n" + "x" * 10000 + "tail")
        message = self.rejected("attempts 96..101 of 101", "retry-96", "#101 ", r"timeout\n", "...")
        self.assertNotIn("retry-95", message)
        self.assertNotIn("tail", self.stderr.getvalue())
        self.assertEqual(len(message.splitlines()), 8)
        self.assertLess(len(self.stderr.getvalue()), 4096)


if __name__ == "__main__":
    unittest.main(verbosity=2)
