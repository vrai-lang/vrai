"""Timing arithmetic on synthetic job records with concurrent shards and queue delay."""

from datetime import datetime, timedelta, timezone
import unittest

from cost import measure


def stamp(seconds: int) -> str:
    return (datetime(2026, 1, 1, tzinfo=timezone.utc) + timedelta(seconds=seconds)).isoformat()


def job(name: str, start: int, finish: int) -> dict:
    return dict(name=name, startedAt=stamp(start), completedAt=stamp(finish), conclusion="success")


def arm(prefix: str, build: int, delay: int) -> list[dict]:
    return [job(prefix + "build", 0, build),
            *(job(prefix + f"verify ({i})", build, build + 20) for i in range(11)),
            job(prefix + "verify (11)", build + delay, build + delay + 10),
            job(prefix + "aggregate", build + delay + 10, build + delay + 15)]


class Timing(unittest.TestCase):
    def setUp(self) -> None:
        common = dict(event="push", attempt=1, conclusion="success", headSha="a"*40, createdAt=stamp(0))
        self.pair = dict(common, updatedAt=stamp(190), jobs=[
            *arm("cold / ", 100, 15), *arm("warm / ", 60, 70), job("compare", 145, 190)])
        self.producer = dict(common, updatedAt=stamp(80), jobs=[job("seed", 0, 80)])

    def test_faster_build_can_finish_later_and_cost_more_with_seeding(self) -> None:
        result = measure(self.pair, self.producer)
        self.assertEqual(result["runner_savings_s"], 40)
        self.assertEqual(result["arm_savings_s"], -15)
        self.assertEqual(result["experiment_runner_s"], 335 + 295 + 45 + 80)

    def test_failed_trial_or_missing_shard_is_not_a_speedup(self) -> None:
        with self.assertRaises(ValueError):
            measure(dict(self.pair, conclusion="failure"), self.producer)
        self.pair["jobs"].pop(2)
        with self.assertRaises(ValueError):
            measure(self.pair, self.producer)
