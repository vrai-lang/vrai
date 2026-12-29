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


def ring_result(request: str) -> dict:
    receipt = dict(statement="RefineStatementV11.Claim", invariants="proposed", request=request)
    target = dict(position=5, index=0, spec=["ring_spec.spock#main"], map=["State", "as_spec"],
                  standing="selected", open=False)
    return dict(status="verified-full", engine="induction", semantics="v1.1", receipt=receipt,
                refinements=[target], step_properties=dict(position=7, names=["at_rest"]))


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

    def ring_replies(self, listed: dict, unlisted: dict) -> str:
        """Both invocations use the same temporary path. Answer according to the source there."""
        self.binary.write_text(f"""#!{sys.executable}
import json
import sys
from pathlib import Path

source = Path(sys.argv[2])
if sys.argv[3:] != ["--model", "three_steps", "--experimental-source-certificate", "--experimental-source-limit", "1"]:
    raise SystemExit("expected the limit-1 ring check")
result = {listed!r} if "[State::sound, State::passed]" in source.read_text() else {unlisted!r}
for target in result.get("refinements", []):
    target["spec"] = [str(source.parent / name) for name in target["spec"]]
print(json.dumps(dict(model="three_steps", experimental=True, unsigned=True, profile={smoke.PROFILE!r}, result=result)))
""")
        self.binary.chmod(0o755)
        return str(self.binary)

    def test_steps_and_maps_requires_distinct_source_requests(self) -> None:
        listed, unlisted = ring_result("ab" * 32), ring_result("cd" * 32)
        smoke.steps_and_maps(self.ring_replies(listed, unlisted))
        for result in (listed, unlisted):
            with self.subTest(result=result), self.assertRaisesRegex(SystemExit, "smoke failed"):
                smoke.steps_and_maps(self.ring_replies(result, result))

    def test_steps_and_maps_checks_both_inductions(self) -> None:
        good = ring_result("ab" * 32)
        other = ring_result("cd" * 32)
        receipt = good["receipt"]
        target = good["refinements"][0]
        steps = good["step_properties"]
        changes = [
            dict(status="verified-projected"), dict(engine="finite"), dict(semantics="v1"),
            dict(receipt=dict(receipt, statement="StepStatementV11.Claim")),
            dict(receipt=dict(receipt, invariants="declared")),
            dict(scope=dict(omitted=[["refines", 5]], constraints=[], pending=[])),
            dict(failure=dict(refinementStep=dict(position=5, index=0))),
            dict(engine_comparison="not-compared"),
            dict(step_properties=dict(steps, names=[])), dict(step_properties=dict(steps, names=["other"])),
            dict(step_properties=dict(steps, position=6)), dict(step_properties=dict(steps, position=7.0)),
            dict(refinements=[]), dict(refinements=[target, target]),
        ]
        changes.extend(dict(receipt=dict(receipt, request=value)) for value in ("", "AB" * 32, "a" * 63, 1))
        changes.extend(dict(refinements=[dict(target, **change)]) for change in (
            dict(spec=["other.spock#main"]), dict(spec=["ring_spec.spock#other"]), dict(map=["State", "other"]),
            dict(standing="unasked"), dict(open=True), dict(open=0), dict(position=4), dict(position=5.0),
            dict(index=1), dict(index=False), dict(index=0.0)))
        missing = {k: v for k, v in good.items() if k != "receipt"}
        for changed in [missing, *(good | change for change in changes)]:
            for side, pair in (("unlisted", (other, changed)), ("listed", (changed, other))):
                with self.subTest(side=side, changed=changed), self.assertRaisesRegex(SystemExit, "smoke failed"):
                    smoke.steps_and_maps(self.ring_replies(*pair))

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
