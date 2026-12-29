"""Exercise the smoke checks with a binary that prints one JSON reply and exits."""
import json
import sys
import tempfile
import unittest
from pathlib import Path

import smoke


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

    def test_fair_refinement_requires_literal_false(self) -> None:
        request = dict(standing="fair", open=False)
        result = dict(status="verified-full", engine="finite", refinements=[request])
        smoke.fair_refinement(self.reply("arrives", result))
        for value in (0, True):
            request["open"] = value
            with self.subTest(value=value), self.assertRaisesRegex(SystemExit, "smoke failed"):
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

    def wrong_map(self, position: int | float = 3, index: int | float = 0, exit_code: int = 1) -> None:
        step = dict(position=position, index=index)
        result = dict(status="refuted", failure=dict(refinementStep=step))
        smoke.wrong_map(self.reply("wrong_step", result, exit_code))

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
