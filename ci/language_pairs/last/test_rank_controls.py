"""Exercise the live pair checks with collected records in place of the binaries."""
from contextlib import redirect_stderr, redirect_stdout
from copy import deepcopy
from io import StringIO
import json
import os
from pathlib import Path
import subprocess
import unittest
from unittest.mock import patch

import rank_controls
from cases import BIN, DUMPS, FLAGS
from test_rank_evidence import case

REVISION = "12" * 20
TOOLS = {tool: f"{i:064x}" for i, tool in enumerate([BIN, *DUMPS, "lean"])}


class RankControls(unittest.TestCase):
    def setUp(self) -> None:
        self.decreasing = case("decreasing", "distance", "RankingStatementV11.Eventually.Certified", "ab" * 32)
        self.constant = case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "cd" * 32)

    def check_pair(self) -> str:
        records = {"decreasing": self.decreasing, "constant_rank": self.constant}
        output = StringIO()
        with patch.object(rank_controls, "collect", lambda entry, model, log: records[model]), redirect_stdout(output):
            captured = rank_controls.projected_pair(Path("attempts.jsonl"))
        self.assertEqual(captured, records)
        return output.getvalue()

    def test_failed_decrease_still_accepts_the_same_live_goal(self) -> None:
        decreasing, constant = self.check_pair().splitlines()
        self.assertIn("RankingStatementV11.Eventually.Certified", decreasing)
        self.assertIn("RankingStatementV11.Eventually.Failed", constant)

    def test_individually_valid_answers_cannot_share_one_request(self) -> None:
        self.constant = case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "ab" * 32)
        with self.assertRaisesRegex(ValueError, "distinct models"):
            self.check_pair()

    def test_failed_decrease_cannot_become_a_refutation(self) -> None:
        self.constant["answer"][0] = 1
        self.constant["answer"][1]["result"]["status"] = "refuted"
        with self.assertRaisesRegex(AssertionError, "projected ranking receipt"):
            self.check_pair()

    def test_consistently_moved_ranking_is_still_the_wrong_occurrence(self) -> None:
        result = self.constant["answer"][1]["result"]
        for owner in (result, result["receipt"]):
            owner["projected_rank"]["selection"]["position"] = 6
        result["scope"]["omitted"][-1] = ["rankings", 6]
        self.constant["attempts"][0]["reason"] = "projected: fairness@3, properties@4, rankings@6"
        with self.assertRaisesRegex(ValueError, "constant_rank"):
            self.check_pair()

    def test_pair_still_requires_each_replay(self) -> None:
        self.decreasing["attempts"][0]["replay"] = 0
        with self.assertRaisesRegex(ValueError, "audit mismatch"):
            self.check_pair()

    def capture(self, *, missed=True, kernel=True) -> str:
        records = {"decreasing": self.decreasing, "constant_rank": self.constant}
        output = StringIO()
        outcome = dict(kind="property", name="State::finishes") if missed else dict(kind="ok")

        def collect(entry, model, log):
            print(model)
            return records.pop(model)

        def projected_controls(command, *, cwd, check, stdout):
            print("kernel progress", file=stdout)
            if not kernel and check:
                raise subprocess.CalledProcessError(1, command)

        checker = rank_controls.CORPUS["check"]
        with (
            patch.dict(os.environ, RANK_CONTROLS_JSON=REVISION),
            patch.object(checker, "compiler", return_value=Path("lean")),
            patch.object(checker, "library", return_value=Path("build/lib")),
            patch.object(rank_controls, "digest", side_effect=lambda path: TOOLS[str(path)]),
            patch.object(rank_controls, "collect", collect),
            patch.object(rank_controls, "invoke", return_value=[int(missed), dict(outcome=outcome, unchecked=[])]),
            patch.object(subprocess, "run", projected_controls),
            redirect_stdout(output), redirect_stderr(StringIO()),
        ):
            try:
                rank_controls.main()
            except Exception:
                self.assertEqual(output.getvalue(), "", "published before controls passed")
                raise
        return output.getvalue()

    def test_one_packet_preserves_both_complete_histories(self) -> None:
        attempts = self.constant["attempts"]
        attempts.insert(0, attempts[0] | dict(status="unverified", statement="-", audit=0, replay=0))
        expected = deepcopy({"decreasing": self.decreasing, "constant_rank": self.constant})
        packet = rank_controls.validate_packet(self.capture(), REVISION, TOOLS)
        self.assertEqual(packet["diagnostic"], "rank-controls")
        self.assertEqual(packet["cases"], expected)
        self.assertEqual(packet["profiles"], DUMPS)
        self.assertEqual(packet["flags"], FLAGS)
        self.assertEqual(packet["ordinary"], ["--json", "--no-cache"])
        self.assertNotEqual(packet["run"], json.loads(self.capture())["run"])

    def test_failed_controls_publish_nothing(self) -> None:
        with self.assertRaises(ValueError):
            self.capture(missed=False)
        with self.assertRaises(subprocess.CalledProcessError):
            self.capture(kernel=False)

    def test_saved_packet_requires_matching_provenance(self) -> None:
        text = self.capture()
        packet = json.loads(text)
        with self.assertRaisesRegex(ValueError, "revision"):
            rank_controls.validate_packet(text, "34" * 20, TOOLS)
        with self.assertRaisesRegex(ValueError, "tool"):
            rank_controls.validate_packet(text, REVISION, TOOLS | {"lean": "ef" * 32})
        for change in (dict(flags=[]), dict(ordinary=[]), dict(run=""), dict(profiles=DUMPS[::-1]),
                       dict(cases={"constant_rank": self.constant})):
            with self.subTest(change=change), self.assertRaises(ValueError):
                rank_controls.validate_packet(json.dumps(packet | change), REVISION, TOOLS)

    def test_saved_pair_rejects_corrupt_evidence(self) -> None:
        text = self.capture()
        for fault in ("shared request", "false index", "missing audit", "altered scope", "fake refutation"):
            packet = json.loads(text)
            cases = packet["cases"]
            constant = cases["constant_rank"]
            result = constant["answer"][1]["result"]
            if fault == "shared request":
                cases["constant_rank"] = case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed",
                                              cases["decreasing"]["attempts"][0]["request"])
            elif fault == "false index":
                for owner in (result, result["receipt"]):
                    owner["projected_rank"]["selection"]["index"] = False
            elif fault == "missing audit":
                del constant["attempts"][0]["audit"]
            elif fault == "altered scope":
                result["scope"]["omitted"].pop()
            else:
                result["failure"] = {"propertyFalse": {"index": 0, "position": 4}}
            with self.subTest(fault=fault), self.assertRaises((ValueError, AssertionError)):
                rank_controls.validate_packet(json.dumps(packet), REVISION, TOOLS)


if __name__ == "__main__":
    unittest.main()
