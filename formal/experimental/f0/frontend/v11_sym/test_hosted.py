"""The plan of the hosted jobs and the choice of pieces. `just hosted-test`."""
import unittest

import hosted


def names(jobs: list) -> list:
    return [j["name"] for j in jobs]


class Plan(unittest.TestCase):
    def test_all_targets_are_each_proved_once(self) -> None:
        jobs = hosted.plan("all")
        targets = [hosted.named(r) for r in hosted.table(hosted.HERE / "targets.tsv")]
        whole = [j["name"] for j in jobs["proofs"]]
        self.assertCountEqual(whole + names(jobs["split"]), targets)
        self.assertEqual(len({j["id"] for j in jobs["proofs"] + jobs["split"]}), len(targets))

    def test_a_heavy_target_has_one_job_for_each_share(self) -> None:
        jobs = hosted.plan("ewd998::five")
        self.assertEqual(jobs["proofs"], [])
        (heavy,) = jobs["split"]
        self.assertGreater(heavy["shards"], 1)
        self.assertEqual([j["shard"] for j in jobs["pieces"]], list(range(heavy["shards"])))

    def test_suites_and_the_mutants_of_one_model(self) -> None:
        jobs = hosted.plan("controls mutants:barriers::six,controls")
        self.assertEqual([(j["name"], j["models"]) for j in jobs["proofs"]],
                         [("controls", ""), ("mutants", "barriers::six")])
        everything = hosted.plan("mutants mutants:barriers::six")
        self.assertEqual([(j["name"], j["models"]) for j in everything["proofs"]], [("mutants", "")])

    def test_what_is_not_listed_is_refused(self) -> None:
        for run in ("", "nothing::here", "controls;true", "mutants:nothing::here", "$(true)"):
            with self.subTest(run=run), self.assertRaises(SystemExit):
                hosted.plan(run)


class Shares(unittest.TestCase):
    def test_every_piece_is_in_exactly_one_share(self) -> None:
        shares = []
        for shard in range(3):
            share = hosted.Pieces.__new__(hosted.Pieces)
            share.shard, share.shards = shard, 3
            shares.append(share)
        for name in ("Start0", "Startframe0", "Own4", "Step435", "Next0x2", "Edge7"):
            self.assertEqual(sum(s.mine(name) for s in shares), 1, name)
        for name in hosted.JOINS:
            self.assertFalse(any(s.mine(name) for s in shares), name)


if __name__ == "__main__":
    unittest.main()
