"""Exercise the live pair checks with collected records in place of the binaries."""
from contextlib import redirect_stdout
from io import StringIO
from pathlib import Path
import unittest
from unittest.mock import patch

import rank_controls
from test_rank_evidence import case


class RankControls(unittest.TestCase):
    def setUp(self) -> None:
        self.decreasing = case("decreasing", "distance", "RankingStatementV11.Eventually.Certified", "ab" * 32)
        self.constant = case("constant_rank", "flat", "RankingStatementV11.Eventually.Failed", "cd" * 32)

    def check_pair(self) -> str:
        records = {"decreasing": self.decreasing, "constant_rank": self.constant}
        output = StringIO()
        with patch.object(rank_controls, "collect", lambda entry, model, log: records[model]), redirect_stdout(output):
            rank_controls.projected_pair(Path("attempts.jsonl"))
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


if __name__ == "__main__":
    unittest.main()
