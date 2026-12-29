"""Exercise the trace runner with raw probe responses in place of the binaries."""
from contextlib import redirect_stdout
from copy import deepcopy
from io import StringIO
from pathlib import Path
import unittest
from unittest.mock import patch

import trace_controls
from test_decl_evidence import captures, result


class TraceControls(unittest.TestCase):
    def setUp(self) -> None:
        self.cases = captures()
        self.probed = []

    def probe(self, entry: str, model: str, log: Path) -> dict:
        self.probed.append(model)
        case = self.cases[model]
        code, stock = case["stock"]
        answer = case["answer"]
        _, _, source, _, name = case["command"]
        self.assertEqual((entry, model), (trace_controls.ENTRY, name))
        ordinary = dict(stock, spec=source, model=name, distinct=2, expectation_matched=code == 0)
        attempts = [dict(a, audit=dict(processes=a["audit"]), replay=dict(processes=a["replay"]))
                    for a in case["attempts"]]
        return dict(entry=source, model=name, lower=case["lowered"], attempts=attempts,
                    ordinary=[code, ordinary, ""], experimental=[*answer, ""])

    def rows(self):
        with patch.object(trace_controls, "probe", self.probe), redirect_stdout(StringIO()):
            return trace_controls.declaration_rows(Path("attempts.jsonl"))

    def test_one_probe_per_model_and_four_declaration_rows(self) -> None:
        attempts = self.cases["log_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], status="unverified", reason="timeout", audit=0, replay=0))
        rows = self.rows()
        self.assertEqual(self.probed, list(self.cases))
        self.assertEqual([r.setting for r in rows],
                         ["setting.hidden", "setting.inputs", "setting.environment", "setting.log"])
        self.assertEqual([r.evidence for r in rows], ["declaration only"] * 4)
        self.assertEqual(dict(pair for r in rows for pair in r.requests),
                         {name: case["attempts"][-1]["request"] for name, case in self.cases.items()})

    def test_distinct_models_cannot_share_a_valid_request(self) -> None:
        request = result(self.cases["log_ok"])["receipt"]["request"]
        case = self.cases["decoder_swap"]
        case["attempts"][0]["request"] = result(case)["receipt"]["request"] = request
        with self.assertRaisesRegex(ValueError, "reused request"):
            self.rows()

    def test_wrong_source_cannot_be_relabelled_as_the_fixture(self) -> None:
        self.cases["hidden_ok"]["command"][2] = "ci/language_pairs/last/trace.spock"
        with self.assertRaisesRegex(ValueError, "wrong source"):
            self.rows()

    def test_final_attempt_must_carry_the_safety_route(self) -> None:
        self.cases["inputs_bad"]["attempts"][0]["route"] = "proposed"
        with self.assertRaisesRegex(ValueError, "wrong safety attempt"):
            self.rows()

    def test_earlier_attempt_for_another_request_is_not_discarded(self) -> None:
        attempts = self.cases["inputs_ok"]["attempts"]
        attempts.insert(0, dict(attempts[0], request="ab" * 32, status="unverified", reason="timeout"))
        with self.assertRaisesRegex(ValueError, "request"):
            self.rows()

    def test_ordinary_failing_step_must_still_be_send(self) -> None:
        self.cases["inputs_bad"]["stock"][1]["trace"][1]["action"] = "State::reset"
        with self.assertRaisesRegex(ValueError, "wrong failing action"):
            self.rows()

    def reject_binding(self, model: str, trace: dict) -> None:
        answer = result(self.cases[model])
        answer["trace"] = trace
        answer["receipt"]["trace"] = deepcopy(trace)
        with self.assertRaisesRegex(ValueError, "wrong safety answer or declaration"):
            self.rows()

    def test_valid_decoder_swap_with_safety_unchanged(self) -> None:
        self.reject_binding("decoder_violation", result(self.cases["log_bad"])["trace"])

    def test_absent_environment_cannot_replace_empty_even_with_matching_owners(self) -> None:
        self.reject_binding("environment_none", result(self.cases["environment_default"])["trace"])

    def test_reordered_inputs_with_unchanged_owners(self) -> None:
        trace = deepcopy(result(self.cases["ordered_inputs"])["trace"])
        trace["inputs"]["names"].reverse()
        self.reject_binding("ordered_inputs", trace)


if __name__ == "__main__":
    unittest.main()
