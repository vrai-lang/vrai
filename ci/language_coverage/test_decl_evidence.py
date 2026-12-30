"""Offline mutation controls for the declarations in last/trace_controls.py."""
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
import unittest

from cases import BIN
from decl_evidence import validate_declarations

ENTRY = "ci/language_pairs/last/trace_controls.spock"


def listing(position: int, *names: str) -> dict:
    return dict(position=position, names=list(names))


def capture(model: str, bad: bool, trace: dict) -> dict:
    """Synthetic run.collect record. The digest stands in for a logged request."""
    request = sha256(model.encode()).hexdigest()
    outcome = dict(kind="invariant", name="State::small") if bad else dict(kind="ok")
    steps = [dict(action=None, args=[], state=dict(n=0)), dict(action="State::send", args=[], state=dict(n=2))]
    stock = dict(outcome=outcome, unchecked=[], trace=steps if bad else [])
    receipt = dict(statement="SourceStatementV11.Claim", request=request, trace=deepcopy(trace))
    result = dict(semantics="v1.1", trace=deepcopy(trace), receipt=receipt)
    if trace["hidden"] is not None:
        result["hidden"] = deepcopy(trace["hidden"])
    if bad:
        result.update(status="refuted", engine="finite", states=2, failure={"predicateFalse": {"slot": 0}},
                      scope=dict(omitted=[], constraints=[], pending=[]))
    else:
        result.update(status="verified-full", engine="induction")
        receipt["invariants"] = "proposed"
    record = dict(model=model, unsigned=True, experimental=True, result=result,
                  profile=["experimental-ghost-carriers", "experimental-generic-functions", "experimental-struct-lets"])
    attempt = dict(model=model, request=request, statement=receipt["statement"], status=result["status"],
                   route="spans" if bad else "proposed", audit=1, replay=1, reason="-")
    return dict(command=[BIN, "check", ENTRY, "--model", model],
                files={ENTRY: sha256(Path(ENTRY).read_bytes()).hexdigest()}, lowered=[None, None],
                stock=[int(bad), stock], answer=[int(bad), record], attempts=[attempt])


def captures() -> dict:
    # Explicit positions and owners from the live controls, independent of
    # the adapter's handling of inherited slots and implicit ownership.
    cases = {}

    def add(models: tuple[str, ...], send: str, reset: str, line: str, **settings: dict) -> None:
        trace = dict(evidence="declaration only", hidden=None, inputs=None, environment=None, log=None,
                     owners=[["State::send", send], ["State::reset", reset], ["State::line", line]])
        trace.update(settings)
        for index, model in enumerate(models):
            cases[model] = capture(model, index == 1, trace)

    hidden = listing(4, "send")
    reset = listing(5, "reset")
    add(("hidden_ok", "hidden_bad"), "environment", "test", "test", hidden=hidden)
    add(("inputs_ok", "inputs_bad"), "test", "system", "system", inputs=listing(4, "send"))
    add(("inputs_none", "inputs_none_bad"), "system", "system", "system", inputs=listing(4))
    add(("environment_ok", "environment_bad"), "environment", "test", "system",
        hidden=hidden, inputs=reset, environment=listing(6, "send"))
    add(("environment_none", "environment_none_bad"), "system", "test", "system",
        hidden=hidden, inputs=reset, environment=listing(6))
    add(("environment_default", "environment_default_bad"), "environment", "test", "system",
        hidden=hidden, inputs=reset)
    add(("log_ok", "log_bad"), "test", "test", "test", log=listing(4, "line"))
    add(("decoder_swap", "decoder_violation"), "test", "test", "test", log=listing(4, "reverse"))
    add(("ordered_inputs",), "test", "test", "system", inputs=listing(4, "reset", "send"))
    add(("ordered_environment",), "environment", "environment", "system",
        hidden=listing(4, "send", "reset"), inputs=listing(5), environment=listing(6, "reset", "send"))
    return cases


def result(case: dict) -> dict:
    return case["answer"][1]["result"]


class DeclarationEvidence(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = captures()

    def test_four_declarations_only_across_both_safety_outcomes(self) -> None:
        original = deepcopy(self.cases)
        rows = validate_declarations(self.cases)
        self.assertEqual([r.setting for r in rows],
                         ["setting.hidden", "setting.inputs", "setting.environment", "setting.log"])
        self.assertEqual([r.evidence for r in rows], ["declaration only"] * 4)
        self.assertEqual([len(r.requests) for r in rows], [2, 5, 7, 4])
        self.assertEqual(dict(pair for r in rows for pair in r.requests),
                         {m: c["attempts"][0]["request"] for m, c in original.items()})
        self.assertEqual(self.cases, original)

    def reject_trace(self, model: str, trace: dict) -> None:
        # Change both copies together. Keep command, request and safety fixed.
        case = deepcopy(self.cases[model])
        answer = result(case)
        answer["trace"] = trace
        answer["receipt"]["trace"] = deepcopy(trace)
        if trace.get("hidden") is not None:
            answer["hidden"] = deepcopy(trace["hidden"])
        with self.assertRaisesRegex(ValueError, "safety answer or declaration"):
            validate_declarations(self.cases | {model: case})

    def test_swapped_valid_decoder_for_safe_and_refuted_models(self) -> None:
        for model, other in (("decoder_swap", "log_ok"), ("log_bad", "decoder_violation")):
            with self.subTest(model=model):
                self.reject_trace(model, result(self.cases[other])["trace"])

    def test_absent_and_empty_lists_are_distinct_even_with_consistent_owners(self) -> None:
        for model, key, replacement in (("inputs_none", "inputs", None),
                                        ("hidden_ok", "inputs", listing(5)),
                                        ("environment_none_bad", "environment", None),
                                        ("environment_default", "environment", listing(6))):
            with self.subTest(model=model):
                trace = result(self.cases[model])["trace"]
                self.reject_trace(model, trace | {key: replacement})
                owners = deepcopy(trace["owners"])
                if key == "inputs":
                    for pair in owners:
                        if pair[1] != "environment":
                            pair[1] = "system" if replacement else "test"
                else:
                    owners[0][1] = "system" if replacement else "environment"
                self.reject_trace(model, trace | {key: replacement, "owners": owners})

    def test_reordering_each_list_preserves_members_but_invalidates_evidence(self) -> None:
        for model, key in (("ordered_inputs", "inputs"), ("ordered_environment", "environment"),
                           ("ordered_environment", "hidden")):
            with self.subTest(key=key):
                trace = deepcopy(result(self.cases[model])["trace"])
                trace[key]["names"].reverse()
                self.reject_trace(model, trace)

    def test_owner_order_identity_and_role(self) -> None:
        trace = result(self.cases["inputs_bad"])["trace"]
        owners = trace["owners"]
        for changed in (owners[::-1], owners[:-1], owners + owners[:1],
                        [["State::reverse", "test"], *owners[1:]], [["State::send", "system"], *owners[1:]]):
            with self.subTest(owners=changed):
                self.reject_trace("inputs_bad", trace | dict(owners=changed))

    def test_every_trace_field_required_including_nulls(self) -> None:
        trace = result(self.cases["environment_ok"])["trace"]
        for key in trace:
            with self.subTest(key=key):
                self.reject_trace("environment_ok", {k: v for k, v in trace.items() if k != key})

    def test_no_extra_claim_or_changed_setting(self) -> None:
        trace = result(self.cases["environment_ok"])["trace"]
        for change in (dict(evidence="verified"), dict(quiescent=True), dict(hidden=listing(4, "reset")),
                       dict(inputs=listing(4, "reset")), dict(environment=dict(position=6.0, names=["send"])),
                       dict(environment=listing(6, "send", "send")), dict(log=listing(7, "line"))):
            with self.subTest(change=change):
                self.reject_trace("environment_ok", trace | change)

    def test_missing_or_stale_copy(self) -> None:
        for where in ("result", "receipt"):
            for remove in (True, False):
                with self.subTest(where=where, remove=remove), self.assertRaises(ValueError):
                    case = deepcopy(self.cases["decoder_swap"])
                    answer = result(case)
                    target = answer if where == "result" else answer["receipt"]
                    if remove:
                        del target["trace"]
                    else:
                        target["trace"]["log"] = listing(4, "line")
                    validate_declarations(self.cases | {"decoder_swap": case})

    def test_hidden_also_bound_outside_trace(self) -> None:
        del result(self.cases["hidden_bad"])["hidden"]
        with self.assertRaises(ValueError):
            validate_declarations(self.cases)

    def test_case_set_source_command_and_lowering(self) -> None:
        model = "log_ok"
        for change in (dict(files={ENTRY: "a" * 64}), dict(command=[BIN, "check", ENTRY, "--model", "decoder_swap"]),
                       dict(lowered=[None, "error"]), dict(answer=None), dict(attempts=[])):
            with self.subTest(change=change), self.assertRaises(ValueError):
                validate_declarations(self.cases | {model: self.cases[model] | change})
        with self.assertRaises(ValueError):
            validate_declarations(self.cases | {"extra": self.cases[model]})
        del self.cases["ordered_inputs"]
        with self.assertRaises(ValueError):
            validate_declarations(self.cases)

    def test_digest_mismatch_malformed_or_reused_across_models(self) -> None:
        original = self.cases["log_ok"]["attempts"][0]["request"]
        other = self.cases["decoder_swap"]["attempts"][0]["request"]
        for receipt, attempt in ((original, "a" * 64), ("b" * 64, original), (other, other),
                                 ("x" * 64, "x" * 64), ("ab", "ab")):
            with self.subTest(receipt=receipt, attempt=attempt), self.assertRaises(ValueError):
                case = deepcopy(self.cases["log_ok"])
                result(case)["receipt"]["request"] = receipt
                case["attempts"][0]["request"] = attempt
                validate_declarations(self.cases | {"log_ok": case})

    def test_zero_request_rejected_even_when_receipt_and_attempts_agree(self) -> None:
        for model, original in self.cases.items():
            with self.subTest(model=model):
                case = deepcopy(original)
                result(case)["receipt"]["request"] = "0" * 64
                for attempt in case["attempts"]:
                    attempt["request"] = "0" * 64
                with self.assertRaisesRegex(ValueError, f"{model}: wrong request"):
                    validate_declarations(self.cases | {model: case})

    def test_leading_zero_request_survives_a_retry(self) -> None:
        case = self.cases["hidden_ok"]
        request = "0" * 63 + "1"
        result(case)["receipt"]["request"] = request
        attempts = case["attempts"]
        attempts[0]["request"] = request
        attempts.insert(0, dict(attempts[0], status="unverified", reason="timeout", audit=0, replay=0))
        rows = validate_declarations(self.cases)
        requests = dict(pair for row in rows for pair in row.requests)
        self.assertEqual(requests["hidden_ok"], request)
        self.assertEqual(len(set(requests.values())), 18)

    def test_attempt_binds_model_status_statement_and_audit(self) -> None:
        for change in (dict(model="log_ok"), dict(status="verified-full"), dict(statement="Other"),
                       dict(audit=0), dict(replay=True), dict(route="proposed"), dict(reason="omitted")):
            with self.subTest(change=change), self.assertRaises(ValueError):
                case = deepcopy(self.cases["log_bad"])
                case["attempts"][0].update(change)
                validate_declarations(self.cases | {"log_bad": case})
        self.cases["log_bad"]["attempts"].insert(0, self.cases["log_ok"]["attempts"][0])
        with self.assertRaises(ValueError):
            validate_declarations(self.cases)

    def test_whole_graph_success_requires_finite_answer(self) -> None:
        case = self.cases["log_ok"]
        case["attempts"][0]["route"] = "whole"
        with self.assertRaises(ValueError):
            validate_declarations(self.cases)
        result(case)["engine"] = "finite"
        del result(case)["receipt"]["invariants"]
        self.assertEqual(len(validate_declarations(self.cases)), 4)

    def test_both_exits_require_the_expected_integer(self) -> None:
        for key in ("answer", "stock"):
            for code in (0, True, 1.0):
                with self.subTest(key=key, code=code), self.assertRaises(ValueError):
                    case = deepcopy(self.cases["hidden_bad"])
                    case[key][0] = code
                    validate_declarations(self.cases | {"hidden_bad": case})

    def test_ordinary_outcome_and_failing_send(self) -> None:
        for change in (dict(outcome=dict(kind="ok")), dict(outcome=dict(kind="invariant", name="State::other")),
                       dict(unchecked=["small"]), dict(trace=[]), dict(back_to=0)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                case = deepcopy(self.cases["inputs_bad"])
                case["stock"][1].update(change)
                validate_declarations(self.cases | {"inputs_bad": case})
        for change in (dict(action="State::line"), dict(state=dict(n=2.0))):
            with self.subTest(change=change), self.assertRaises(ValueError):
                case = deepcopy(self.cases["inputs_bad"])
                case["stock"][1]["trace"][1].update(change)
                validate_declarations(self.cases | {"inputs_bad": case})

    def test_initial_action_and_nullary_steps_on_every_refutation(self) -> None:
        for model, original in self.cases.items():
            if result(original)["status"] != "refuted":
                continue
            for index, change in ((0, dict(action="State::send")), (1, dict(args=[True])), (0, dict(args=[True]))):
                with self.subTest(model=model, step=index, change=change), self.assertRaises(ValueError):
                    case = deepcopy(original)
                    case["stock"][1]["trace"][index].update(change)
                    validate_declarations(self.cases | {model: case})

    def test_no_safety_or_scope_drift(self) -> None:
        for change in (dict(status="verified-full"), dict(states=2.0), dict(failure={"predicateFalse": {"slot": False}}),
                       dict(scope=dict(constraints=[], pending=[], omitted=[["inputs", 4]])), dict(fault_free=True)):
            with self.subTest(change=change), self.assertRaises(ValueError):
                case = deepcopy(self.cases["inputs_bad"])
                result(case).update(change)
                validate_declarations(self.cases | {"inputs_bad": case})
        result(self.cases["inputs_ok"])["status"] = "verified-projected"
        with self.assertRaises(ValueError):
            validate_declarations(self.cases)


if __name__ == "__main__":
    unittest.main()
