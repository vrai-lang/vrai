"""Exercise the smoke checks with a binary that prints one JSON reply and exits."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

import smoke


def fair_result(mapping: str = "low") -> dict:
    closed = dict(position=3, index=0, open=False)
    spec = "formal/experimental/f0/frontend/v11/controls/fair_refine/target.spock#rises"
    weak = dict(position=2, index=0, strong=False, names=[], values=[])
    receipt = dict(statement="FairRefineStatementV11.Claim", request="4d" * 32)
    return dict(
        status="verified-full", engine="finite", semantics="v1.1", receipt=receipt,
        refinements=[dict(closed, spec=[spec], map=["State", mapping], standing="fair")],
        fair=dict(request=receipt["request"], vacant=[], fairness=[weak, dict(weak, index=1, strong=True)],
                  requests=[dict(closed, standing=dict(selected=[weak.copy()]))]))


class SmokeTypes(unittest.TestCase):
    def setUp(self) -> None:
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.binary = Path(tmp.name, "spock")

    def reply(self, model: str, result: dict, exit_code: int = 0, **changes: object) -> str:
        record = dict(model=model, experimental=True, unsigned=True, profile=smoke.PROFILE, result=result)
        record.update(changes)
        self.binary.write_text(f"#!{sys.executable}\nprint({json.dumps(record)!r})\nraise SystemExit({exit_code})\n")
        self.binary.chmod(0o755)
        return str(self.binary)

    def test_flags_require_literal_true(self) -> None:
        result = dict(status="verified-full")
        self.assertEqual(smoke.check(self.reply("arrives", result), smoke.FAIRLY, "arrives"), result)
        for flag in ("experimental", "unsigned"):
            for value in (1, 1.0, False):
                binary = self.reply("arrives", result, **{flag: value})
                with self.subTest(flag=flag, value=value), self.assertRaisesRegex(SystemExit, "smoke failed"):
                    smoke.check(binary, smoke.FAIRLY, "arrives")

    def test_envelope_still_requires_the_model_profile_and_exact_keys(self) -> None:
        for changes in (dict(model="other"), dict(profile=[]), dict(extra=True)):
            record = dict(model="arrives", result=dict(status="verified-full"))
            binary = self.reply(**(record | changes))
            with self.subTest(changes=changes), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.check(binary, smoke.FAIRLY, "arrives")

    def test_fair_refinement_requires_a_matching_receipt(self) -> None:
        result = fair_result()
        smoke.fair_refinement(self.reply("arrives", result))
        minimal = dict(status="verified-full", engine="finite", refinements=[dict(standing="fair", open=False)])
        for name, changed in [
                ("minimal", minimal),
                ("no receipt", {k: v for k, v in result.items() if k != "receipt"}),
                ("no fair", {k: v for k, v in result.items() if k != "fair"}),
                ("swapped request", dict(result, fair=dict(result["fair"], request="ab" * 32))),
                ("wrong statement", dict(result, receipt=dict(result["receipt"], statement="RefineStatementV11.Claim"))),
                ("lasso", dict(result, fair=dict(result["fair"], lasso=dict(back=0, states=[dict(x=0)]))))]:
            with self.subTest(name=name), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.fair_refinement(self.reply("arrives", changed))
        for digest in ("", "X" * 64, 1):
            result["receipt"]["request"] = result["fair"]["request"] = digest
            with self.subTest(digest=digest), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.fair_refinement(self.reply("arrives", result))

    def test_fair_refinement_requires_one_closed_target_and_its_evidence(self) -> None:
        for part in ("refinements", "requests"):
            for change in (dict(open=0), dict(open=True), dict(index=False), dict(position=4), dict(index=1)):
                result = fair_result()
                entries = result["refinements"] if part == "refinements" else result["fair"]["requests"]
                entries[0].update(change)
                with self.subTest(part=part, change=change), self.assertRaisesRegex(SystemExit, "smoke failed"):
                    smoke.fair_refinement(self.reply("arrives", result))
        result = fair_result()
        fair = result["fair"]
        request = fair["requests"][0]
        for change in (dict(requests=[]), dict(requests=[request, request]), dict(vacant=[dict(position=2, index=0)]),
                       dict(requests=[dict(request, standing=dict(selected=[]))])):
            with self.subTest(change=change), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.fair_refinement(self.reply("arrives", dict(result, fair=dict(fair, **change))))
        with self.assertRaisesRegex(SystemExit, "smoke failed"):
            smoke.fair_refinement(self.reply("arrives", fair_result("same")))
        request["standing"]["selected"][0]["index"] = False
        with self.assertRaisesRegex(SystemExit, "smoke failed"):
            smoke.fair_refinement(self.reply("arrives", result))

    def test_steps_and_maps_requires_literal_false(self) -> None:
        request = dict(open=False)
        result = dict(status="verified-full", engine="induction", step_properties=dict(names=["at_rest"]),
                      refinements=[request])
        smoke.steps_and_maps(self.reply("three_steps", result))
        for value in (0, True):
            request["open"] = value
            with self.subTest(value=value), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.steps_and_maps(self.reply("three_steps", result))

    def wrong_map(self, position: int | float = 3, index: int | float = 0, exit_code: int = 1,
                  **changes: object) -> None:
        step = dict(position=position, index=index)
        result = dict(fair_result("same"), status="refuted", failure=dict(refinementStep=step), states=3,
                      scope=dict(omitted=[["fairness", 2]], constraints=[], pending=[]))
        result.update(changes)
        smoke.wrong_map(self.reply("wrong_step", result, exit_code))

    def test_wrong_map_omits_fairness_without_a_lasso(self) -> None:
        for omitted in ([], [["fairness", 1]], [["fairness", 2.0]], [["fairness", 2], ["refines", 3]]):
            with self.subTest(omitted=omitted), self.assertRaisesRegex(SystemExit, "smoke failed"):
                self.wrong_map(scope=dict(omitted=omitted, constraints=[], pending=[]))
        fair = fair_result("same")["fair"]
        for change in (dict(lasso=dict(back=0, states=[dict(x=0)])), dict(request="ab" * 32), dict(requests=[])):
            with self.subTest(change=change), self.assertRaisesRegex(SystemExit, "smoke failed"):
                self.wrong_map(fair=dict(fair, **change))

    def test_wrong_map_requires_integer_coordinates(self) -> None:
        self.wrong_map()
        for changes in (dict(index=False), dict(index=0.0), dict(position=3.0)):
            with self.subTest(changes=changes), self.assertRaisesRegex(SystemExit, "smoke failed"):
                self.wrong_map(**changes)

    def test_wrong_map_rejects_a_different_step(self) -> None:
        for changes in (dict(index=1), dict(position=4)):
            with self.subTest(changes=changes), self.assertRaisesRegex(SystemExit, "smoke failed"):
                self.wrong_map(**changes)

    def test_wrong_map_requires_exit_one(self) -> None:
        with self.assertRaisesRegex(SystemExit, "exit 0"):
            self.wrong_map(exit_code=0)
