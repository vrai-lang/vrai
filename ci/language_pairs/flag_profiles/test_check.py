"""Offline controls for the two single-source packets. No binaries or cached proofs needed."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from hashlib import sha256
from io import StringIO
import json
import os
import subprocess
import sys
import unittest
from unittest.mock import patch

import check

REVISION = "ab" * 20
GUARD, PATTERN = "guard_match", "pattern"


def example(stem: str) -> dict:
    """Synthetic dumper, ordinary CLI and independently logged proof replies."""
    guard = stem == GUARD
    name = stem + "/gate"
    features = check.profiles(stem)
    tools = {tool: sha256(tool.encode()).hexdigest() for tool in check.tool_names(stem)}
    source = check.entry(stem)

    def lowering(build: str, fixture: str) -> dict:
        path = check.entry(fixture)
        names = [fixture + "_bad", fixture + "_ok"]
        refusal = check.REFUSALS[fixture]
        inventory = []
        if build == fixture + "/gate":
            refusal = None
            inventory = [dict(model=model, invariant=["State::safe"] if guard else [],
                              temporal=[] if guard else ["State::safe"], step_property=[], refinement=[], fairness=0)
                         for model in names]
        return dict(command=[build + "/examples/surface_ast_dump", "--inventory", path], exit=0,
                    files={path: check.digest(check.ROOT / path)}, models=names, inventory=inventory,
                    lowered=dict.fromkeys(names, refusal))

    cases = {}
    for broken in (False, True):
        model = stem + ("_bad" if broken else "_ok")
        stock = dict(spec=source, model=model, expected="ok", passed=not broken, expectation_matched=not broken,
                     unchecked=[], distinct=2, outcome=dict(kind="ok"), trace=[])
        request = sha256(model.encode()).hexdigest()
        statement = ("Source" if guard else "Temporal") + "StatementV11.Claim"
        result = dict(status="verified-full", engine="finite", semantics="v1.1",
                      receipt=dict(request=request, statement=statement))
        profile = ["experimental-ghost-carriers"]
        if not guard:
            profile += ["experimental-generic-functions", "experimental-struct-lets", "experimental-predicate-patterns"]
            prop = dict(position=2, index=0, standing="selected", open=False)
            result["temporal"] = dict(request=request, properties=[prop])
        if broken:
            stock.update(outcome=dict(kind="invariant", name="State::safe"),
                         trace=[dict(action=None, args=[], state=dict(n=0))])
            result.update(status="refuted", scope=dict(omitted=[], pending=[], constraints=[]))
            if guard:
                stock["distinct"] = 3
                stock["trace"] += [dict(action="State::advance", args=[2], state=dict(n=n)) for n in (1, 2)]
                result.update(states=3, failure=dict(predicateFalse=dict(slot=0)))
            else:
                stock["trace"].append(dict(action="State::jump", args=[], state=dict(n=2)))
                result.update(states=2, failure=dict(propertyFalse=dict(position=2, index=0)))
                result["temporal"]["lasso"] = dict(states=[dict(n=0), dict(n=2)], back=0)
        record = dict(model=model, experimental=True, unsigned=True, result=result, profile=profile)
        final = dict(model=model, request=request, statement=statement, status=result["status"], reason="-",
                     route=("spans" if guard else "lasso") if broken else "whole",
                     replay=dict(processes=1), audit=dict(processes=1))
        cases[model] = dict(command=[name + "/spock", "check", source, "--model", model],
                            files={source: check.digest(check.ROOT / source)}, stock=[int(broken), stock],
                            answer=[int(broken), record], attempts=[final])
    return dict(diagnostic="flag-profiles", id=check.IDS[stem], revision=REVISION, run="cd" * 16,
                tools=tools, features=features, ordinary=["--json", "--no-cache"],
                flags=["--experimental-source-certificate"], cases=cases,
                lowering={key: lowering(key, stem) for key in features},
                isolation=lowering(name, PATTERN if guard else GUARD))


class FlagProfiles(unittest.TestCase):
    def reject(self, packet: dict, path: list, value: object, reason: str) -> None:
        changed = deepcopy(packet)
        target = changed
        for key in path[:-1]:
            target = target[key]
        target[path[-1]] = value
        with self.subTest(path=path, value=value), self.assertRaisesRegex(ValueError, reason):
            check.validate_packet(json.dumps(changed), REVISION, packet["tools"])

    def test_honest_pairs_and_independent_provenance(self):
        for stem in (GUARD, PATTERN):
            packet = example(stem)
            raw = json.dumps(packet)
            self.assertEqual(check.validate_packet(raw, REVISION, packet["tools"]), packet)
            with self.assertRaisesRegex(ValueError, "wrong revision"):
                check.validate_packet(raw, "cd" * 20, packet["tools"])
            self.reject(packet, ["tools", "lean"], "ff" * 32, "wrong tool digests")
            self.reject(packet, ["run"], "0" * 32, "wrong revision or run")
            self.reject(packet, ["id"], check.IDS[PATTERN if stem == GUARD else GUARD], "wrong tool digests")
            self.reject(packet, ["cases"], {stem + "_ok": packet["cases"][stem + "_ok"]}, "wrong models")
            self.reject(packet, ["flags"], check.FLAGS + ["--experimental-allow-projection"], "wrong command")
            self.reject(packet, ["features", stem + "/gate"], check.GATE, "wrong feature set")
            self.reject(packet, ["isolation", "lowered"], {}, "wrong lowering")
            self.reject(packet, ["lowering", stem + "/gate", "inventory"], [], "wrong lowering")
            for name in ("stock/release", "stock/gate"):
                self.reject(packet, ["lowering", name, "lowered", stem + "_bad"], None, "wrong lowering")
            with self.assertRaisesRegex(ValueError, "duplicate JSON key"):
                check.validate_packet('{"run":"other",' + raw[1:], REVISION, packet["tools"])

    def test_both_sides_require_the_actual_ordinary_result_and_final_audit(self):
        for stem in (GUARD, PATTERN):
            packet = example(stem)
            for model, case in packet["cases"].items():
                prefix = ["cases", model]
                final = case["attempts"][-1]
                timeout = dict(final, status="unverified", reason="resource timeout")
                for path, value, reason in [
                    (["command", 4], "other", "wrong command"),
                    (["files", check.entry(stem)], "ee" * 32, "stale source"),
                    (["stock", 1, "spec"], "wrong.spock", "wrong ordinary target"),
                    (["stock", 1, "outcome"], {"kind": "deadlock"}, "ordinary outcome"),
                    (["stock", 1, "back_to"], 0, "unexpected ordinary witness"),
                    (["stock", 1, "unchecked"], ["State::safe"], "unchecked duty"),
                    (["stock", 0], bool(case["stock"][0]), "wrong exits"),
                    (["answer", 0], 15, "wrong exits"),
                    (["answer", 1, "profile"], [], "certificate envelope"),
                    (["answer", 1, "experimental"], 1, "certificate envelope"),
                    (["attempts"], [], "missing attempts"),
                    (["attempts"], [final, final], "multiple verdicts"),
                    (["attempts"], [final, timeout], "audit mismatch"),
                    (["attempts", -1, "model"], "other", "attempt for another request"),
                    (["attempts", -1, "statement"], "other", "audit mismatch"),
                    (["attempts", -1, "request"], "dd" * 32, "attempt for another request"),
                    (["attempts", -1, "route"], "other", "wrong final route"),
                    (["attempts", -1, "audit", "processes"], 0, "invalid audit"),
                    (["attempts", -1, "replay", "processes"], True, "invalid replay"),
                    (["attempts", -1, "omitted"], [["properties", 2]], "omitted final duty"),
                ]:
                    self.reject(packet, prefix + path, value, reason)

    def test_ordinary_counts_match_the_reachable_states(self):
        for stem, broken_count in ((GUARD, 3), (PATTERN, 2)):
            packet = example(stem)
            for model, count in ((stem + "_ok", 2), (stem + "_bad", broken_count)):
                path = ["cases", model, "stock", 1]
                self.assertEqual(packet["cases"][model]["stock"][1]["distinct"], count)
                for value in (0, False, 1.0, count - 1, count + 1, float(count)):
                    self.reject(packet, path + ["distinct"], value, "wrong reachable states")

    def test_ordinary_search_metadata_cannot_contradict_the_witness_or_add_a_grade(self):
        for stem in (GUARD, PATTERN):
            packet = example(stem)
            for model, case in packet["cases"].items():
                path = ["cases", model, "stock", 1]
                count = case["stock"][1]["distinct"]
                for value in (0, count - 1, True, float(count)):
                    self.reject(packet, path + ["generated"], value, "invalid ordinary generated")
                for value in (0, count + 1, True, float(count)):
                    self.reject(packet, path + ["depth"], value, "invalid ordinary depth")
                for history in ([2, 1], [1, count + 1], [0], [True], [1.0], None):
                    self.reject(packet, path + ["distinct_by_depth"], history, "invalid ordinary distinct_by_depth")
                grade = dict(statement="GradeStatementV11.Claim", request=case["attempts"][-1]["request"])
                for value in (grade, None):
                    self.reject(packet, path + ["test_grade"], value, "unexpected ordinary test_grade")

    def test_failure_can_count_a_state_before_its_depth_is_complete(self):
        for stem, history in ((GUARD, [1, 2]), (PATTERN, [1])):
            packet = example(stem)
            good = packet["cases"][stem + "_ok"]["stock"][1]
            good.update(generated=3, depth=2, distinct_by_depth=[1, 2])
            bad = packet["cases"][stem + "_bad"]["stock"][1]
            bad.update(generated=bad["distinct"], depth=bad["distinct"], distinct_by_depth=history)
            self.assertEqual(check.validate_packet(json.dumps(packet), REVISION, packet["tools"]), packet)
            self.reject(packet, ["cases", stem + "_ok", "stock", 1, "distinct_by_depth"],
                        [1, 2, 2], "invalid ordinary distinct_by_depth")

    def test_each_inner_action_uses_the_jump_cap(self):
        packet = example(GUARD)
        bad = ["cases", "guard_match_bad"]
        for step in (1, 2):
            for key, value in (("args", [1]), ("args", [2.0]), ("action", "State::jump")):
                self.reject(packet, bad + ["stock", 1, "trace", step, key], value, "ordinary trace")
        self.reject(packet, bad + ["answer", 1, "result", "failure", "predicateFalse", "slot"], False, "guard claim")

    def test_temporal_occurrence_witness_and_omissions(self):
        packet = example(PATTERN)
        for model in ("pattern_ok", "pattern_bad"):
            result = ["cases", model, "answer", 1, "result"]
            for field, value in (("open", 0), ("open", True), ("standing", "other"), ("position", 3), ("index", False)):
                self.reject(packet, result + ["temporal", "properties", 0, field], value, "temporal claim")
            self.reject(packet, result + ["temporal", "request"], "ab" * 32, "temporal claim")
        bad = ["cases", "pattern_bad", "answer", 1, "result"]
        for path, value in [
            (["failure", "propertyFalse", "index"], 0.0),
            (["failure", "propertyFalse", "position"], 1),
            (["temporal", "lasso", "states", 1, "n"], 1),
            (["temporal", "lasso", "back"], False),
            (["temporal", "lasso", "back"], 1),
            (["scope", "omitted"], [["properties", 2]]),
            (["scope", "pending"], [["properties", 2]]),
        ]:
            self.reject(packet, bad + path, value, "temporal claim")
        packet["cases"]["pattern_bad"]["answer"][1]["result"]["temporal"]["lasso"]["back"] = None
        check.validate_packet(json.dumps(packet), REVISION, packet["tools"])

    def test_even_a_matching_audit_cannot_reuse_the_other_request(self):
        for stem in (GUARD, PATTERN):
            packet = example(stem)
            cases = packet["cases"]
            request = cases[stem + "_ok"]["attempts"][-1]["request"]
            bad = cases[stem + "_bad"]
            result = bad["answer"][1]["result"]
            result["receipt"]["request"] = bad["attempts"][-1]["request"] = request
            if stem == PATTERN:
                result["temporal"]["request"] = request
            with self.assertRaisesRegex(ValueError, "reused request"):
                check.validate_packet(json.dumps(packet), REVISION, packet["tools"])

    def test_linker_warnings_preserve_the_reply_and_cannot_mask_failures(self):
        packet = example(GUARD)
        case = packet["cases"]["guard_match_ok"]
        command = case["command"] + check.FLAGS
        reply = json.dumps(case["answer"][1]).encode() + b"\n"
        warning = b"ld64.lld: warning: directory not found for option -L/usr/local/lib\n"

        def validate(code: int, payload: bytes) -> dict:
            proc = subprocess.CompletedProcess(command, code, payload, warning * 4)
            with patch.object(subprocess, "run", return_value=proc):
                case["answer"] = check.invoke(check.ROOT, command, {})
            return check.validate_packet(json.dumps(packet), REVISION, packet["tools"])

        stdout, stderr = StringIO(), StringIO()
        with redirect_stdout(stdout), redirect_stderr(stderr):
            self.assertEqual(validate(0, reply), example(GUARD))
            self.assertIn(repr(warning * 4), stderr.getvalue())
            with self.assertRaisesRegex(ValueError, "wrong exits"):
                validate(1, reply)
            with self.assertRaisesRegex(ValueError, "unexpected exit"):
                validate(2, reply)
            for payload in (b"", b"not JSON", reply + b"{}"):
                with self.subTest(payload=payload), self.assertRaises(json.JSONDecodeError):
                    validate(0, payload)
        self.assertEqual(stdout.getvalue(), "")

    def test_optimized_runner_refuses_before_build_or_output(self):
        for flags, env in [(["-O"], os.environ), (["-OO"], os.environ), ([], dict(os.environ, PYTHONOPTIMIZE="2"))]:
            proc = subprocess.run([sys.executable, "-B", *flags, check.__file__], capture_output=True, text=True, env=env)
            self.assertEqual((proc.returncode, proc.stdout, proc.stderr), (1, "", "flag profile checks require assertions\n"))
            print(flags or ["PYTHONOPTIMIZE=2"], proc.returncode, proc.stderr.strip(), file=sys.stderr)


if __name__ == "__main__":
    unittest.main()
