"""The plan of the hosted jobs, the choice of pieces, what an assembly refuses and what a summary fails.
`just hosted-test`."""
import contextlib
import csv
import io
import tempfile
import threading
import unittest
from pathlib import Path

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


class Assembly(unittest.TestCase):
    TEXT = "theorem step0 : true = true := rfl\n"

    def setUp(self) -> None:
        holder = tempfile.TemporaryDirectory()
        self.addCleanup(holder.cleanup)
        self.share, out = Path(holder.name) / "share", Path(holder.name) / "out"
        self.share.mkdir()
        out.mkdir()
        for suffix, text in (("lean", self.TEXT), ("olean", "checked"), ("log", "")):
            (self.share / f"Step0.{suffix}").write_text(text)
        model = hosted.Assemble.__new__(hosted.Assemble)
        model.dir, model.cpu, model.peak, model.lock, model.failures = out, 0.0, 0.0, threading.Lock(), []
        piece = dict(seconds=2.0, peak=700.0, olean=hosted.digest(self.share / "Step0.olean"))
        model.shipped = {"Step0": (self.share, piece)}
        self.model = model

    def test_a_recorded_piece_is_taken_with_its_cost(self) -> None:
        self.model.module("Step0", self.TEXT)
        self.assertEqual((self.model.dir / "Step0.olean").read_text(), "checked")
        self.assertEqual((self.model.cpu, self.model.peak), (2.0, 700.0))

    def test_a_piece_that_no_job_checked_is_refused(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "no job checked"):
            self.model.module("Step1", self.TEXT)

    def test_the_failure_of_a_piece_job_is_what_is_said(self) -> None:
        self.model.failures = ["Step1: 1 the kernel said no"]
        with self.assertRaisesRegex(RuntimeError, "the kernel said no"):
            self.model.module("Step1", self.TEXT)

    def test_a_piece_with_another_text_or_olean_is_refused(self) -> None:
        with self.assertRaisesRegex(RuntimeError, "not the one"):
            self.model.module("Step0", self.TEXT.replace("true", "false"))
        (self.share / "Step0.olean").write_text("something else")
        with self.assertRaisesRegex(RuntimeError, "not the one"):
            self.model.module("Step0", self.TEXT)


class Summary(unittest.TestCase):
    COVERED = "coffee_can::hundred_beans"  # safe, with its step properties in `detail`

    def verdict(self, name: str, row: dict[str, str]) -> int:
        with tempfile.TemporaryDirectory() as holder:
            found = Path(holder) / "found"
            result = found / f"f0-result-{hosted.ident(name)}"
            result.mkdir(parents=True)
            with (result / "results.tsv").open("w") as f:
                writer = csv.DictWriter(f, hosted.prove["FIELDS"], delimiter="\t", lineterminator="\n")
                writer.writeheader()
                writer.writerow(row)
            with contextlib.redirect_stdout(io.StringIO()):
                return hosted.summary(name, found, Path(holder) / "out")

    def test_the_row_of_the_ledger_passes(self) -> None:
        self.assertEqual(self.verdict(self.COVERED, hosted.ledger()[self.COVERED]), 0)

    def test_a_safe_proof_that_covers_something_else_fails(self) -> None:
        row = dict(hosted.ledger()[self.COVERED], detail="-")
        self.assertEqual(self.verdict(self.COVERED, row), 1)

    def test_a_safe_proof_without_an_audit_root_fails_with_no_ledger_row(self) -> None:
        name = "ewd998::six"  # of open.tsv
        self.assertNotIn(name, hosted.ledger())
        row = dict(hosted.ledger()[self.COVERED], model="six")
        self.assertEqual(self.verdict(name, row), 0)
        self.assertEqual(self.verdict(name, dict(row, audit_roots="0")), 1)


if __name__ == "__main__":
    unittest.main()
